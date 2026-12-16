import RectangleLaw
import Discounts

/-! A pair carries two nested sets and the excess beyond the larger
set. The three successor boxes correspond to a clearance, a repeat,
and a triple. -/
namespace Aloha.Geometry
open Finset Poisson Shape
open scoped Classical
noncomputable section

variable {K : Type}

structure Box (K : Type) where
  S : Finset K
  R : Finset K
  E : Finset K
  sub : S ⊆ R
  disj : Disjoint E R

def Log.box [Fintype K] (P : Log K) (i : ℕ) (x : Multiset K) : Box K :=
  ⟨P.support x,P.full i x,P.broad x \ P.full i x,(P.nested i x).1,sdiff_disjoint⟩

namespace Box
variable (D : Box K) (w : K → ℝ) (B : Finset K)

instance [Fintype K] : Fintype (Box K) :=
  Fintype.ofInjective (fun G => (G.S,G.R,G.E))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl)

def outside : Box K :=
  ⟨D.S \ B,D.R \ B,D.E \ B,
    fun _ h => mem_sdiff.mpr ⟨D.sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,
    D.disj.mono sdiff_subset sdiff_subset⟩

def inside (triple : Bool) : Box K where
  S := D.S ∩ B
  R := D.R ∩ B
  E := if triple then D.E ∪ (D.R \ B) else D.E ∩ B
  sub := inter_subset_inter_right D.sub
  disj := by
    split
    · exact disjoint_union_left.mpr ⟨D.disj.mono_right inter_subset_left,
        disjoint_left.mpr fun k a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2⟩
    exact D.disj.mono inter_subset_left inter_subset_left

def price := value (len w D.S) (len w D.R) (len w D.E)
def t := len w (D.S \ B)
def u := len w (D.S ∩ B)
def l := len w (D.E \ B)
def e := len w (D.E ∩ B)
def left := len w (D.R \ B)
def width := len w (D.R ∩ B)

def stepCost (triple : Bool) (x z : K) :=
    D.price w -
      onRect (D.R \ B) (D.S \ B) (fun _ _ => (D.outside B).price w) x z -
      onRect (D.R ∩ B) (D.S ∩ B) (fun _ _ => (D.inside B triple).price w) x z -
      onRect (D.S ∩ B) (D.S \ B)
        (fun _ _ => if triple then 0 else survivorRate (D.t w B)) x z

def decrease (n : ℕ) (x z : K) := byCount (D.stepCost w B false x z) (D.stepCost w B true x z) 0 n

theorem at_pair {x z : K} (a : x ∈ D.R) (b : z ∈ D.S) (triple : Bool) :
    D.stepCost w B triple x z =
    D.price w - (if x ∉ B ∧ z ∉ B then (D.outside B).price w else 0) -
      (if x ∈ B ∧ z ∈ B then (D.inside B triple).price w else 0) -
      (if triple = false ∧ x ∈ D.S ∧ x ∈ B ∧ z ∉ B then survivorRate (D.t w B) else 0) := by
  cases triple <;> simp [stepCost,onRect,a,b,and_assoc]

theorem cancel {r R d : ℝ} (p : 0 ≤ r) (s : r ≤ R) :
    R*r*value r R d = F r d/2 := by
  rcases p.eq_or_lt with e|h
  · rw [← e]
    simp [F,raw,min_eq_left cp.le]
  have r0 := h.trans_le s
  unfold value
  field_simp

theorem area_price (wn : 0 ≤ w) :
    len w D.R*len w D.S*D.price w = F (len w D.S) (len w D.E)/2 :=
  cancel (len_nn wn _) (len_le wn D.sub)

theorem survivor_eq (r : ℝ) : r * survivorRate r = survivor r := by
  by_cases q : r = 0
  · subst r
    simp [survivor,rp.le]
  exact mul_div_cancel₀ _ q

theorem excess (triple : Bool) :
    len w (D.inside B triple).E = D.e w B + if triple then D.l w B+D.left w B else 0 := by
  cases triple with
  | false => simp [inside,e]
  | true =>
    have q : Disjoint D.E (D.R \ B) := D.disj.mono_right sdiff_subset
    have r := len_parts w D.E B
    change len w (D.E ∪ (D.R \ B)) = D.e w B + (D.l w B + D.left w B)
    unfold e l left
    have g : len w (D.E ∪ (D.R \ B)) = len w D.E + len w (D.R \ B) := sum_union q
    linarith only [g,r]

def adjusted (triple : Bool) :=
  drop (D.t w B) (D.u w B) (D.l w B) (D.e w B)
    (if triple then D.l w B+D.left w B else 0) -
    (if triple then 0 else 2*D.u w B*survivor (D.t w B))

theorem integration (wn : 0 ≤ w) (triple : Bool) :
    area w D.R D.S (D.stepCost w B triple) = D.adjusted w B triple / 2 := by
  have q : D.S ∩ B ⊆ D.R := inter_subset_left.trans D.sub
  have r : len w (D.R \ B)*len w (D.S \ B)*(D.outside B).price w =
      F (D.t w B) (D.l w B)/2 := (D.outside B).area_price w wn
  have s : len w (D.R ∩ B)*len w (D.S ∩ B)*(D.inside B triple).price w =
      F (D.u w B) (len w (D.inside B triple).E)/2 := (D.inside B triple).area_price w wn
  change area w D.R D.S (fun x z => D.price w -
      onRect (D.R \ B) (D.S \ B) (fun _ _ => (D.outside B).price w) x z -
      onRect (D.R ∩ B) (D.S ∩ B) (fun _ _ => (D.inside B triple).price w) x z -
      onRect (D.S ∩ B) (D.S \ B) (fun _ _ => if triple then 0 else survivorRate (D.t w B)) x z) = _
  rw [area_sub,area_sub,area_sub,area_const,area_rectangle _ sdiff_subset sdiff_subset,
    area_rectangle _ inter_subset_left inter_subset_left,area_rectangle _ q sdiff_subset,
    D.area_price w wn,r,s,excess,adjusted,drop,len_parts w D.S B,len_parts w D.E B]
  change F (D.t w B+D.u w B) (D.l w B+D.e w B)/2 - _ - _ -
    D.u w B*D.t w B*(if triple then 0 else survivorRate (D.t w B)) = _
  rw [mul_assoc (D.u w B) (D.t w B)]
  cases triple <;> simp only [Bool.false_eq_true,if_false,if_true,survivor_eq] <;> ring

#print axioms integration
end Box
end
end Aloha.Geometry
