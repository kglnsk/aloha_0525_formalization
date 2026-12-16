import PaymentTable

/-! Exterior classes, the set of third-row positions, and
restoration of every old collision even on the first-row extension. -/
namespace Aloha.Geometry
open Finset Poisson
open scoped Classical
noncomputable section

variable {K : Type}

theorem count_le {S T : Finset K} (h : S ⊆ T) (x : Multiset K) :
    Poisson.count S x ≤ Poisson.count T x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons k x ih =>
    by_cases q : k ∈ S
    · simp [Poisson.count,q,h q] at ih ⊢
      exact ih
    by_cases t : k ∈ T <;> simp [Poisson.count,t,q] at ih ⊢ <;> omega

theorem count_parts (S B : Finset K) (x : Multiset K) :
    Poisson.count S x = Poisson.count (S \ B) x + Poisson.count (S ∩ B) x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons k x ih =>
    by_cases q : k ∈ S <;> by_cases t : k ∈ B <;>
      simp [Poisson.count,q,t] at ih ⊢ <;> omega

theorem count_one (S : Finset K) (k : K) (x : Multiset K) :
    Poisson.count S (k ::ₘ x) = Poisson.count S x + if k ∈ S then 1 else 0 := by
  by_cases q : k ∈ S <;> simp [Poisson.count,q]

namespace Log
variable (P : Log K) (B : Finset K) (x : Multiset K)

def exterior (j : ℕ) := P.known j + Poisson.count (P.old j \ B) x
def pivotal (j : ℕ) := P.background x j = 1 ∧ P.exterior B x j = 0

def short (z : K) (j : ℕ) :=
  j ≤ P.last ∧ 2 ≤ P.background x j ∧
  P.exterior B x j + (if z ∈ P.old j then 1 else 0) < 2

def admissible (z : K) := ∀ j, ¬ P.short B x z j
def uniqueOutside (z : K) :=
  ∃ d ∈ x, d ∉ B ∧ ∀ j, P.short B x z j → d ∈ P.old j

def classify (z : K) :=
  if P.admissible B x z then Exterior.admissible else
  if P.uniqueOutside B x z then Exterior.special else Exterior.other

theorem omitted (j : ℕ) : P.background x j =
    P.exterior B x j + Poisson.count (P.old j ∩ B) x := by
  rw [background,exterior,count_parts _ B,add_assoc]

theorem vacant (q : Poisson.count B x = 0) (j : ℕ) :
    P.background x j = P.exterior B x j := by
  rw [omitted,show Poisson.count (P.old j ∩ B) x = 0 from
    Nat.eq_zero_of_le_zero ((count_le inter_subset_right x).trans_eq q),add_zero]

theorem empty_class (q : Poisson.count B x = 0) (z : K) :
    P.classify B x z = Exterior.admissible := by
  apply if_pos
  rintro j ⟨_,h,t⟩
  rw [P.vacant B x q j] at h
  omega

theorem shortage {j : ℕ} {z : K} (q : Poisson.count B x ≤ 1) (s : P.short B x z j) :
    P.background x j = 2 ∧ P.exterior B x j = 1 ∧
      Poisson.count (P.old j ∩ B) x = 1 ∧ z ∉ P.old j := by
  have h := (count_le (inter_subset_right (s₁:=P.old j) (s₂:=B)) x).trans q
  have u := P.omitted B x j
  obtain ⟨_,d,r⟩ := s
  by_cases a : z ∈ P.old j
  · rw [if_pos a] at r
    omega
  rw [if_neg a] at r
  exact ⟨by omega,by omega,by omega,a⟩

variable [Fintype K]

theorem extended {k z : K} (hk : k ∈ P.broad x) (hz : z ∈ P.support x) :
    P.holds (k ::ₘ z ::ₘ x) := by
  intro j hj
  have a := (mem_filter.mp hk).2 j hj
  have b : P.background x j ≤ 1 → z ∈ P.old j := fun t =>
    of_decide_eq_true ((mem_filter.mp hz).2 j hj t)
  unfold background at *
  rw [count_one,count_one]
  grind

def band (i : ℕ) : Band (P.box i x) B where
  T := (P.full i x \ B).filter (fun k => ∀ j, j ≤ P.last → P.pivotal B x j → k ∈ P.old j)
  small := by
    intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(P.nested i x).1 a,b⟩,fun j v q => ?_⟩
    exact of_decide_eq_true ((mem_filter.mp a).2 j v q.1.le)
  large := filter_subset _ _
  kind := P.classify B x

theorem no_exclusion (i : ℕ) (q : Poisson.count B x = 0) :
    (P.band B x i).T = P.full i x \ B := by
  refine filter_true_of_mem fun k _ j _ e => ?_
  have h := P.vacant B x q j
  rw [e.1,e.2] at h
  contradiction

/-- At an admissible z, after reinstating both outside points, the
old constraints hold on the exterior exactly for positions in T′. -/
theorem tight_iff (i : ℕ) {z k : K}
    (zs : z ∈ P.support x) (kr : k ∈ P.full i x \ B) :
    (∀ j, j ≤ P.last → 2 ≤ P.exterior B x j +
      (if z ∈ P.old j then 1 else 0)+(if k ∈ P.old j then 1 else 0)) ↔
      k ∈ (P.band B x i).T ∧ ∀ j, P.short B x z j →
        P.exterior B x j + (if z ∈ P.old j then 1 else 0) = 1 ∧ k ∈ P.old j := by
  constructor
  · intro h
    refine ⟨mem_filter.mpr ⟨kr,fun j v e => ?_⟩,fun j s => ?_⟩
    · have a := h j v
      rw [e.2] at a
      grind
    · have a := h j s.1
      have b := s.2.2
      grind
  rintro ⟨h,s⟩ j v
  have p := (mem_filter.mp h).2 j v
  have b : P.background x j ≤ 1 → z ∈ P.old j := fun t =>
    of_decide_eq_true ((mem_filter.mp zs).2 j v t)
  have a : P.background x j = 0 → k ∈ P.old j := fun q =>
    of_decide_eq_true ((mem_filter.mp (mem_sdiff.mp kr).1).2 j v (Or.inl q))
  have g : P.background x j = 1 → P.exterior B x j = 0 → k ∈ P.old j := fun q r => p ⟨q,r⟩
  have l := P.omitted B x j
  have t := s j
  unfold short at t
  grind

theorem tight (i : ℕ) {z k : K}
    (zs : z ∈ P.support x) (kr : k ∈ P.full i x \ B) (ok : P.admissible B x z) :
    (∀ j, j ≤ P.last → 2 ≤ P.exterior B x j +
      (if z ∈ P.old j then 1 else 0)+(if k ∈ P.old j then 1 else 0)) ↔
      k ∈ (P.band B x i).T :=
  (P.tight_iff B x i zs kr).trans ⟨And.left,fun h => ⟨h,fun j u => (ok j u).elim⟩⟩

#print axioms extended
#print axioms tight
end Log
end
end Aloha.Geometry
