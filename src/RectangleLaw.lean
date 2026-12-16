import Rectangle
import Area

/-! Ordered density from the true old-collision event and deletion of
two occurrences. Old collisions are numbered from zero to last.
Weights are restricted to the currently uncleared region.
The number already delivered from each old query is fixed. -/
namespace Aloha.Geometry
open Finset Poisson Rectangle
open scoped Classical
noncomputable section

structure Log (K : Type) where
  last : ℕ
  old : ℕ → Finset K
  known : ℕ → ℕ

namespace Log
variable {K : Type} (P : Log K)

def bits (k : K) (j : ℕ) := decide (k ∈ P.old j)
def background (x : Multiset K) (j : ℕ) := P.known j + Poisson.count (P.old j) x
def holds (x : Multiset K) := ∀ j, j ≤ P.last → 2 ≤ P.background x j

/-- Conditions for an order apart from the observed collision
responses themselves. Counts here are on the restored configuration. -/
def tracked (i : ℕ) (k l : K) (x : Multiset K) :=
  i ≤ P.last ∧ ∀ j, j ≤ P.last →
    (j < i → k ∈ P.old j → P.background (k ::ₘ l ::ₘ x) j ≠ 2) ∧
    (j = i → P.background x j = 0 ∧ k ∈ P.old j ∧ l ∈ P.old j) ∧
    (i < j → P.background (k ::ₘ l ::ₘ x) j = 2 → (k ∈ P.old j ↔ l ∈ P.old j))

theorem restored (k l : K) (x : Multiset K) (j : ℕ) :
    P.background (k ::ₘ l ::ₘ x) j =
      Rectangle.count (P.background x j) (P.bits k j) (P.bits l j) := by
  by_cases a : k ∈ P.old j <;> by_cases b : l ∈ P.old j <;>
    simp [background,Poisson.count,Rectangle.count,bits,a,b] <;> omega

theorem active (i : ℕ) (k l : K) (x : Multiset K) :
    P.holds (k ::ₘ l ::ₘ x) ∧ P.tracked i k l x ↔
      Active i P.last (P.background x) (P.bits k) (P.bits l) := by
  simp only [holds,tracked,Active,Local,restored,bits,decide_eq_true_eq,decide_eq_decide]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b,fun j v => ⟨a j v,c j v⟩⟩
  rintro ⟨a,b⟩
  exact ⟨fun j v => (b j v).1,a,fun j v => (b j v).2⟩

variable [Fintype K]

def broad (x : Multiset K) :=
  univ.filter (fun k : K => ∀ j, j ≤ P.last → P.background x j = 0 → k ∈ P.old j)
def full (i : ℕ) (x : Multiset K) :=
  univ.filter (fun k => InR i P.last (P.background x) (P.bits k))
def support (x : Multiset K) :=
  univ.filter (fun k => InS P.last (P.background x) (P.bits k))

theorem nested (i : ℕ) (x : Multiset K) :
    P.support x ⊆ P.full i x ∧ P.full i x ⊆ P.broad x := by
  simp only [support,full,broad,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro k h j v e
    exact h j v (by omega)
  intro k h j v e
  exact of_decide_eq_true (h j v (Or.inl e))

theorem permitted (i : ℕ) (k l : K) (x : Multiset K) :
    P.holds (k ::ₘ l ::ₘ x) ∧ P.tracked i k l x ↔
      Origin i P.last (P.background x) ∧ k ∈ P.full i x ∧ l ∈ P.support x := by
  simp only [active,rectangle,full,support,mem_filter,mem_univ,true_and]

theorem reversible {i : ℕ} {k l : K} {x : Multiset K}
    (obs : P.holds (k ::ₘ l ::ₘ x)) (act : P.tracked i k l x) :
    P.tracked i l k x ↔ k ∈ P.support x := by
  have q : P.holds (l ::ₘ k ::ₘ x) := by rw [Multiset.cons_swap]; exact obs
  have t := reverseOrder ((P.active i k l x).mp ⟨obs,act⟩)
  simpa only [← P.active,q,true_and,support,mem_filter,mem_univ] using t

def total (i : ℕ) (f : K → K → Multiset K → ℝ) (x : Multiset K) :=
  ind P.holds x * pairs (fun k l y => if P.tracked i k l y then f k l y else 0) x

def density (w : K → ℝ) (i : ℕ) (f : K → K → Multiset K → ℝ) (x : Multiset K) :=
  if Origin i P.last (P.background x) then
    area w (P.full i x) (P.support x) (fun k l => f k l x) else 0

/-- Area integral on the complete rectangle, with true Poisson
weights and no conditional-probability denominator. -/
theorem law {w : K → ℝ} (wn : 0 ≤ w) (i : ℕ) {f : K → K → Multiset K → ℝ}
    (b : ∀ k j, Bdd (f k j)) :
    U w (P.total i f) = U w (P.density w i f) := by
  let G := fun k j x => ind P.holds (k ::ₘ j ::ₘ x)*
    (if P.tracked i k j x then f k j x else 0)
  have bd (k j : K) : Bdd (G k j) :=
    ((Bdd.indicator P.holds).comp (fun x => k ::ₘ j ::ₘ x)).mul
      ((b k j).ite (bdd_const 0) (P.tracked i k j))
  have eq : P.total i f = pairs G := funext (fun x => pair_restore _ _ x)
  rw [eq,integrated_pairs wn bd]
  apply U_congr wn
  intro x _
  have ge (k j : K) : G k j x =
      if Origin i P.last (P.background x) then
        onRect (P.full i x) (P.support x) (fun k l => f k l x) k j else 0 := by
    have e := P.permitted i k j x
    unfold G ind onRect
    split_ifs <;> simp only [one_mul,zero_mul] <;> tauto
  simp_rw [ge]
  rw [density]
  split
  · apply area_all
  simp

#print axioms law
end Log
end
end Aloha.Geometry
