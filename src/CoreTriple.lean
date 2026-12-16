import RepeatCost

/-! Inside a triple, a point outside the core witnesses an earlier
pair of the other two labels, and conversely. -/
namespace Aloha.Time
open Finset
open scoped Classical
noncomputable section

theorem triple_extend {P : Type} [Fintype P] {H : History P} {t : ℕ} {a b : P}
    (c : arity H t = 3) (u : H t a) (v : H t b) (d : a ≠ b) : ∃ y, Triple H t a b y := by
  have n : ¬ people H t ⊆ {a,b} := fun h => by
    have := card_le_card h
    unfold arity at c
    simp [c,d] at this
  obtain ⟨y,g,e⟩ := not_subset.mp n
  simp at e
  exact ⟨y,triple_of_three c u v (person.mp g) d (Ne.symm e.1) (Ne.symm e.2)⟩

end
end Aloha.Time
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

variable {J I : Type} {W : Reference.Word K J I}
namespace Parts
variable (s : A.Parts z x)
variable (m : A.tape.Matches t A.z) (p : A.tape.Catalog t W)
include s


theorem core_count (h : Time.Triple A.H t u v y) :
    Poisson.count (W.window z).core x =
      (if A.loc u ∈ (W.window z).core then 1 else 0) +
      (if A.loc v ∈ (W.window z).core then 1 else 0) +
      if A.loc y ∈ (W.window z).core then 1 else 0 := by
  rw [s.triple h]
  change Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ A.loc y ::ₘ 0) = _
  rw [count_one,count_one,count_one,count_zero]
  omega

include m p in
theorem off_core (h : Time.Triple A.H t u v y) :
    A.loc y ∉ (W.window z).core ↔ Earlier A.H t u v := by
  rw [p.memCore]
  constructor
  · intro a
    push Not at a
    obtain ⟨i,g,e,n⟩ := a
    have b : 2 ≤ arity A.H i := collision_arity.mp ((m.busy_iff g.1).mp g.2)
    have r := s.total i
    rw [s.triple h,e] at r
    change arity A.H i = 0 + Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ A.loc y ::ₘ 0) at r
    rw [count_one,count_one,count_one,count_zero,if_neg n] at r
    have a : A.loc u ∈ A.tape.ask i := by_contra fun ng => by rw [if_neg ng] at r; split at r <;> omega
    have d : A.loc v ∈ A.tape.ask i := by_contra fun ng => by rw [if_neg ng] at r; split at r <;> omega
    rw [if_pos a,if_pos d] at r
    exact ⟨i,g.1,pair_of_two (by omega) a d h.ab⟩
  rintro ⟨i,l,q⟩ a
  have e := s.exact_inner q h.left h.mid
  exact (not_or_intro h.ac.symm h.bc.symm) ((q.mem y).mp (a i (m.seen_of_pair l q) e))

theorem core_two (h : Time.Triple A.H t u v y) (a : Poisson.count (W.window z).core x = 2)
    (b : A.loc y ∉ (W.window z).core) :
    A.loc u ∈ (W.window z).core ∧ A.loc v ∈ (W.window z).core := by
  rw [s.core_count (W:=W) h,if_neg b] at a
  split_ifs at a <;> first | omega | exact ⟨by assumption,by assumption⟩

theorem outside_core (h : Time.Triple A.H t u v y)
    (a : Poisson.count (W.window z).core x ≠ 3) :
    ∃ r d e, Time.Triple A.H t r d e ∧ A.loc e ∉ (W.window z).core := by
  by_cases q : A.loc y ∈ (W.window z).core
  · by_cases g : A.loc u ∈ (W.window z).core
    · refine ⟨_,_,_,h.swap,?_⟩
      intro r
      rw [s.core_count (W:=W) h,if_pos q,if_pos g,if_pos r] at a
      exact a rfl
    exact ⟨_,_,_,h.cycle,g⟩
  exact ⟨_,_,_,h,q⟩

#print axioms off_core
end Parts

end
end Aloha.Frame
