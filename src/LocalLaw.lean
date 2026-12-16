import TightSet
import Schedule
import MeckeCompare

/-! The expected cost of an active order at one origin, on the true
old-collision event, is covered by the four-row table. This statement
uses the selected profile at the length of the query. -/
namespace Aloha.Geometry
open Finset Poisson Pricing
open scoped Classical
noncomputable section

instance : Fintype Exterior :=
  Fintype.ofInjective (fun c => match c with
    | .admissible => (0 : Fin 3)
    | .special => 1
    | .other => 2)
    (by intro a b; cases a <;> cases b <;> simp)

variable {K : Type} [Fintype K]

instance {D : Box K} {B : Finset K} : Fintype (Band D B) :=
  Fintype.ofInjective (fun H => (H.T,H.kind))
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl)

theorem bdd_byKernel {A : Type} {f g : A → ℝ} (b : Bdd f) (c : Bdd g) (m : A → ℕ) :
    Bdd (fun x => byCount (f x) (g x) 0 (m x)) :=
  b.ite (c.ite (bdd_const 0) (fun x => m x = 1)) (fun x => m x = 0)

namespace Log
variable (P : Log K) (B : Finset K) (i : ℕ) {w : K → ℝ} (wn : 0 ≤ w) (n : Profile)

theorem row_support (x : Multiset K) (b : Bool) (k z : K)
    (u : ¬ P.holds (k ::ₘ z ::ₘ x)) : (P.band B x i).payment wn n b k z = 0 := by
  let D := P.box i x
  let H := P.band B x i
  have a : D.R ⊆ P.broad x := (P.nested i x).2
  have d : D.S ⊆ P.broad x := D.sub.trans a
  have p : Band.entrance D B b ⊆ P.broad x := by
    cases b
    · exact union_subset (inter_subset_left.trans a)
        (inter_subset_left.trans sdiff_subset)
    exact inter_subset_left.trans a
  have r : H.T ⊆ P.broad x := H.large.trans (sdiff_subset.trans a)
  have f : H.excluded ⊆ P.broad x := sdiff_subset.trans (sdiff_subset.trans a)
  have v {R S : Finset K} (h : R ⊆ P.broad x) (q : S ⊆ D.S) :
      ¬ (k ∈ R ∧ z ∈ S) := fun c => u (P.extended x (h c.1) (q c.2))
  change H.payment wn n b k z = 0
  rw [Band.payment,Band.row1,Band.row2,Band.row3,Band.row4,onRect,onRect,onRect,onRect,
    if_neg (v p inter_subset_left),if_neg (v f inter_subset_left),
    if_neg (v (inter_subset_left.trans d) sdiff_subset),if_neg (v r sdiff_subset)]
  ring

def debit (w : K → ℝ) (k z : K) (x : Multiset K) :=
  (P.box i x).decrease w B (Poisson.count B x) k z

def bill (k z : K) (x : Multiset K) :=
  if Rectangle.Origin i P.last (P.background x) then
    byCount ((P.band B x i).payment wn n false k z) ((P.band B x i).payment wn n true k z)
      0 (Poisson.count B x)
  else 0

theorem support_price (k z : K) (x : Multiset K) :
    ind P.holds (k ::ₘ z ::ₘ x) * P.bill B i wn n k z x = P.bill B i wn n k z x := by
  by_cases q : P.holds (k ::ₘ z ::ₘ x)
  · simp [ind,q]
  simp [ind,q,bill,byCount,P.row_support B i wn n x _ k z q]

theorem debit_bdd (w : K → ℝ) (k z : K) : Bdd (P.debit B i w k z) :=
  bdd_byKernel (Bdd.finite (P.box i) (fun D => D.stepCost w B false k z))
    (Bdd.finite (P.box i) (fun D => D.stepCost w B true k z)) (Poisson.count B)

theorem bill_bdd (k z : K) : Bdd (P.bill B i wn n k z) := by
  let H : Multiset K → Σ D : Box K, Band D B := fun x => ⟨P.box i x,P.band B x i⟩
  have e (b : Bool) : Bdd (fun x => (P.band B x i).payment wn n b k z) :=
    Bdd.finite H (fun c => c.2.payment wn n b k z)
  exact (bdd_byKernel (e false) (e true) (Poisson.count B)).ite
    (bdd_const 0) (fun x => Rectangle.Origin i P.last (P.background x))

theorem dominance {h : ℝ} (v : Scalar.Prices (len w B) h n) (x : Multiset K) :
    P.density w i (P.debit B i w) x ≤
      ∑ k, w k*(∑ z, w z*P.bill B i wn n k z x) := by
  by_cases q : Rectangle.Origin i P.last (P.background x)
  · have t := (P.band B x i).cover wn n v
    unfold density debit Box.decrease bill
    simp only [if_pos q,byCount]
    split_ifs
    · exact t false
    · exact t true
    · simp [area]
  simp [density,bill,q]

def expense (x : Multiset K) := ind P.holds x*pairs (P.bill B i wn n) x

theorem expense_eq : P.expense B i wn n = pairs (P.bill B i wn n) := by
  funext x
  rw [expense,pair_restore]
  simp_rw [P.support_price B i wn n]

theorem table [Schedule] (positive : 0 < len w B) :
    U w (P.total i (P.debit B i w)) ≤
      U w (P.expense B i wn (Schedule.row (len w B))) := by
  let r := Schedule.row (len w B)
  have u := P.debit_bdd B i w
  have b := P.bill_bdd B i wn r
  have v := (Schedule.tests _ positive).prices
  rw [P.law wn i u,expense_eq]
  change _ ≤ U w (pairs (P.bill B i wn r))
  rw [integrated_pairs wn b]
  have bd : Bdd (P.density w i (P.debit B i w)) := by
    let g := fun k z x => onRect (P.full i x) (P.support x)
      (fun a l => P.debit B i w a l x) k z
    have e (k z : K) : Bdd (g k z) :=
      (u k z).ite (bdd_const 0) (fun x => k ∈ P.full i x ∧ z ∈ P.support x)
    have h := (integral_pair_bdd w e).ite (bdd_const 0)
      (fun x => Rectangle.Origin i P.last (P.background x))
    simp only [g,area_all] at h
    exact h
  exact U_mono wn bd (integral_pair_bdd w b) fun x _ => P.dominance B i wn r v x

#print axioms table
end Log
end
end Aloha.Geometry
