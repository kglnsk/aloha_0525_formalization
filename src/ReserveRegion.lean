import ReserveLengths

/-! Common restoring positions are obtained by intersecting the old
pair queries. The last deposit uses only the queries containing both
current members as an exact pair. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K : Type} [Fintype K] {t : ℕ} {A : Frame Q K t} {x y d : Q}

variable (A)

def region (x : Q) := univ.filter (fun k : K =>
  ∀ i, i < t → ∀ d, Time.Pair A.H i x d → k ∈ A.tape.ask i)

def bothRegion := univ.filter (fun k : K =>
  ∀ i, i < t → ∀ x y, Time.Pair A.H t x y → Time.Pair A.H i x y → k ∈ A.tape.ask i)

def addRate (x : Q) := if Enhanced A.H t x then bonusCap A.H t else 0
def baseWidth (x : Q) := len A.w (A.region x ∩ A.B)

def roleRate (x : Q) :=
  mu * f (len A.w (A.region x)) + A.addRate x * f2 (len A.w (A.region x))

def onRole (u : K) (x : Q) :=
  if BackedAt A.H t x ∧ u ∈ A.region x \ A.B then A.roleRate x else 0

def onLast (u : K) := if LastPaid A.H t ∧ u ∈ A.bothRegion \ A.B then
  (delta-beta) * f (len A.w A.bothRegion) else 0

def reserved (x : Q) :=
  if BackedAt A.H t x then Scalar.Pi (A.baseWidth x) + A.addRate x * L2 else 0

def lastBill := if LastPaid A.H t then (delta-beta)*L else 0

def restoring [Fintype Q] (u : K) := (∑ x, A.onRole u x) + A.onLast u
def restoredCost [Fintype Q] := (∑ x, A.reserved x) + A.lastBill

theorem mem_region {u : K} : u ∈ A.region x ↔
    ∀ i, i < t → ∀ d, Time.Pair A.H i x d → u ∈ A.tape.ask i := by
  simp [region]

theorem mem_both {u : K} : u ∈ A.bothRegion ↔
    ∀ i, i < t → ∀ x y, Time.Pair A.H t x y → Time.Pair A.H i x y → u ∈ A.tape.ask i := by
  simp [bothRegion]

omit [Fintype K] in
theorem add_range (x : Q) : 0 ≤ A.addRate x ∧ A.addRate x ≤ nu := by
  unfold addRate
  split
  · exact cap_range _ _
  exact ⟨le_rfl,nupos.le⟩

theorem role_nn (u : K) (x : Q) : 0 ≤ A.onRole u x := by
  unfold onRole
  split
  · exact add_nonneg (mul_nonneg mupos.le (f_range _).1)
      (mul_nonneg (A.add_range x).1 (f2_range _).1)
  exact le_rfl

theorem last_nn (u : K) : 0 ≤ A.onLast u := by
  unfold onLast
  split
  · exact mul_nonneg (by norm_num [delta,beta]) (f_range _).1
  exact le_rfl

theorem restoring_nn [Fintype Q] (u : K) : 0 ≤ A.restoring u :=
  add_nonneg (sum_nonneg fun _ _ => A.role_nn _ _) (A.last_nn _)

theorem restore_role (x : Q) : (∑ u, A.w u * A.onRole u x) ≤ A.reserved x := by
  by_cases h : BackedAt A.H t x
  · simp only [onRole,reserved,h,true_and,if_true,mul_ite,mul_zero,
      ← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
    change len A.w (A.region x \ A.B) * A.roleRate x ≤ _
    rw [roleRate,mul_add]
    refine add_le_add (ordinary_pi (len_parts A.w (A.region x) A.B).symm.le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bonus_length (len_le A.wn sdiff_subset)) (A.add_range _).1
  simp [onRole,reserved,h]

theorem restore_last : (∑ u, A.w u * A.onLast u) ≤ A.lastBill := by
  by_cases h : LastPaid A.H t
  · simp only [onLast,lastBill,h,true_and,if_true,mul_ite,mul_zero,
      ← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
    exact last_length (len_le A.wn sdiff_subset)
  simp [onLast,lastBill,h]

theorem restore_bound [Fintype Q] : (∑ u, A.w u * A.restoring u) ≤ A.restoredCost := by
  simp only [restoring,restoredCost,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm]
  exact add_le_add (sum_le_sum fun x _ => A.restore_role x) A.restore_last

#print axioms restore_bound
end
end Aloha.Frame
