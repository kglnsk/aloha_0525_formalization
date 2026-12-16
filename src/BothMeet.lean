import BothAway

/-! E and the two disjoint classes use the same lengths in the
singleton, mixed-pair and two-point contributions. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h d r p c : ℝ} {n : Profile}
  {f : Multiset K → ℝ} {E D R : Finset K}

structure Classes (E D R : Finset K) : Prop where
  left : D ⊆ Eᶜ
  right : R ⊆ Eᶜ
  disj : Disjoint D R

theorem Classes.capacity (t : Classes E D R) (wn : 0 ≤ w) :
    len w D+len w R ≤ size w -len w E := by
  rw [← len_union w t.disj,← len_compl]
  exact len_le wn (union_subset t.left t.right)

theorem class_sum (wn : 0 ≤ w) (t : Classes E D R) {g : K → ℝ} {A B C : ℝ}
    (m : ∀ k ∉ E, w k ≠ 0 → g k ≤ if k ∈ D then A else if k ∈ R then B else C) :
    ∑ k ∈ Eᶜ, w k*g k ≤
      (size w-len w E-len w D-len w R)*C + len w D*A + len w R*B := by
  have q := union_subset t.left t.right
  have e : len w (Eᶜ \ (D ∪ R)) = size w-len w E-len w D-len w R := by
    rw [len_diff w q,len_compl,len_union w t.disj]
    ring
  rw [← e,← sum_sdiff q,sum_union t.disj,add_assoc _ (len w D*A)]
  apply add_le_add
  · apply sum_cap wn
    intro k hk z
    obtain ⟨u,v⟩ := mem_sdiff.mp hk
    simpa [mt (fun a => mem_union_left R a) v,mt (fun a => mem_union_right D a) v]
      using m k (mem_compl.mp u) z
  apply add_le_add
  · exact sum_cap wn fun k hk z => by simpa [hk] using m k (mem_compl.mp (t.left hk)) z
  exact sum_cap wn fun k hk z => by
    simpa [hk,disjoint_left.mp t.disj.symm hk] using m k (mem_compl.mp (t.right hk)) z

def chi (a b p r : ℝ) (n : Profile) :=
  (n.G0-dotG a n*b)/2 - dotG a n*(p+r)/4

def insideFee (a b p r other : ℝ) (n : Profile) :=
  Y0 a b n - dotG a n*(p+r)/4 - extra a n*other

def meetTotal (a b p r h : ℝ) (n : Profile) :=
  TwoClasses.meet p r b (a-b) (Scalar.I a b h n) (Y0 a b n) (Y1 a b n)
    (dotG a n) (extra a n)

structure MeetCap (w : K → ℝ) (E D R : Finset K) (f : Multiset K → ℝ)
    (a b p r h : ℝ) (n : Profile) : Prop where
  tail : HitTail w E f a h
  single : ∀ k ∈ E, w k ≠ 0 → f {k} ≤ singleBase a b h n - eta
  joint : PairLimit w E f h (2*chi a b p r n-beta)
  line : ∀ k ∈ E, w k ≠ 0 → ∀ j ∉ E, w j ≠ 0 →
    f (k ::ₘ {j})+h ≤ if j ∈ D then insideFee a b p r r n else
      if j ∈ R then insideFee a b p r p n else Y1 a b n

theorem both_meet (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (u : len w D = p) (v : len w R = r) (t : Classes E D R)
    (pr : Prices a h n) (bf : Bdd f) (s : MeetCap w E D R f a b p r h n) :
    U w (hit E f) - birth b/2 ≤ meetTotal a b p r h n := by
  have z : ∀ k ∈ E, w k ≠ 0 → offset w E f a b h n k ≤
      -eta + ((a-b-p-r)*Y1 a b n + p*insideFee a b p r r n + r*insideFee a b p r p n) := by
    intro k hk g
    apply add_le_add (by linarith only [s.single k hk g])
    have e := class_sum (g:=fun j => f (k ::ₘ {j})+h) wn t (s.line k hk g)
    rw [eq,l,u,v] at e
    exact e
  apply (hit_bound wn ap eq l pr bf s.tail z s.joint).trans_eq
  unfold insideFee chi meetTotal TwoClasses.meet Scalar.I
  ring

#print axioms both_meet
end
end Aloha.Poisson
