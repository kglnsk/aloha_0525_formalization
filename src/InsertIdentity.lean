import SurvivorIntegral

/-! One additional point in the outside part of a survivor set.
Its integral is exactly a sum over deletions in the enlarged history. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Poisson
variable {K V : Type}

theorem pairs_sum (S : Finset V) (w : V → ℝ)
    (f : V → K → K → Multiset K → ℝ) (z : Multiset K) :
    ∑ v ∈ S, w v * pairs (f v) z =
      pairs (fun k j x => ∑ v ∈ S, w v * f v k j x) z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S n ih =>
    simp only [sum_insert n,pairs_add,pairs_scale,ih]

end Poisson
namespace Tape
variable {K J I : Type} [Fintype K] (D : Tape K) (t i : ℕ)

def inserts (v k l : K) (x : Multiset K) :=
  D.alone t i k l x ∧ l ∈ D.ask t ∧ Poisson.count (D.ask t) x = 0 ∧
    v ∈ D.soloSet t i x \ D.ask t

def onInsertion (v k l : K) (x : Multiset K) :=
  if D.inserts t i v k l x then solo/rad else 0

def restore (v : K) := pairs (D.onInsertion t i v)
def secondBill (z : Multiset K) := ∑ i ∈ range t, pick (D.restore t i) z

theorem restore_bdd (v : K) : Bdd (D.restore t i v) := by
  have n := div_nonneg sp.le rp.le
  apply pairs_bdd (S:=D.ask i) n
  · intro k l x
    unfold onInsertion
    split <;> simp [n]
  intro k l x h
  by_contra v
  exact h (if_neg fun e => v e.1.two)

variable {D t i} {x : Multiset K} {k l v : K}
  {W : Reference.Word K J I} {w : K → ℝ}

theorem inserts.true_iff (h : D.inserts t i v k l x) (p : D.Represents t W) :
    W.TrueWord (v ::ₘ k ::ₘ l ::ₘ x) ↔ W.TrueWord (k ::ₘ l ::ₘ x) := by
  have a := (solo_mem.mp (mem_sdiff.mp h.2.2.2).1).2
  refine ⟨?_,p.insert a⟩
  intro u
  obtain ⟨e,q,_⟩ := (p.pending_true a).mp u
  exact ⟨e,q,(p.known _).mpr h.1.valid⟩

theorem Represents.insert_sum (p : D.Represents t W) (w : K → ℝ) (i : ℕ)
    (k l : K) (x : Multiset K) :
    (∑ v, w v * (ind W.TrueWord (v ::ₘ k ::ₘ l ::ₘ x) * D.onInsertion t i v k l x)) =
      ind W.TrueWord (k ::ₘ l ::ₘ x) * D.insertFund t i w k l x := by
  have e (v : K) : ind W.TrueWord (v ::ₘ k ::ₘ l ::ₘ x) * D.onInsertion t i v k l x =
      ind W.TrueWord (k ::ₘ l ::ₘ x) * D.onInsertion t i v k l x := by
    by_cases h : D.inserts t i v k l x
    · simp [ind,h.true_iff p]
    simp [onInsertion,h]
  simp_rw [e, mul_left_comm (w _) (ind W.TrueWord (k ::ₘ l ::ₘ x))]
  rw [← mul_sum]
  congr 1
  unfold insertFund
  split
  · next h =>
      have u (v : K) : D.inserts t i v k l x ↔ v ∈ D.soloSet t i x \ D.ask t := by
        simp [inserts,h.1,h.2.1,h.2.2]
      simp only [onInsertion,u,mul_ite,mul_zero]
      rw [← sum_filter,← sum_mul]
      rw [show univ.filter (· ∈ D.soloSet t i x \ D.ask t) = D.soloSet t i x \ D.ask t
        by ext; simp]
      rfl
  next h =>
    apply sum_eq_zero
    intro v _
    rw [onInsertion,if_neg (fun g => h ⟨g.1,g.2.1,g.2.2.1⟩),mul_zero]

theorem Represents.restored (p : D.Represents t W) (w : K → ℝ) (i : ℕ)
    (x : Multiset K) :
    (∑ v, w v * (ind W.TrueWord (v ::ₘ x) * D.restore t i v x)) =
      ind W.TrueWord x * pairs (D.insertFund t i w) x := by
  have e (v : K) : ind W.TrueWord (v ::ₘ x) * D.restore t i v x =
      pairs (fun k l y => ind W.TrueWord (v ::ₘ k ::ₘ l ::ₘ y) * D.onInsertion t i v k l y) x :=
    pair_restore _ (fun y => ind W.TrueWord (v ::ₘ y)) _
  simp_rw [e]
  rw [pairs_sum, pair_restore]
  exact pairs_congr fun k l y _ => p.insert_sum w i k l y

theorem Represents.insert_integral (p : D.Represents t W) (wn : 0 ≤ w) (i : ℕ) :
    W.integral w (pick (D.restore t i)) = W.integral w (pairs (D.insertFund t i w)) := by
  rw [W.pick_integral wn (D.restore_bdd t i)]
  simp_rw [p.restored w i]
  rfl

#print axioms Represents.insert_integral
end Tape
end
end Aloha
