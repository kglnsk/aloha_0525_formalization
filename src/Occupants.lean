import Chronology

/-! Exact cardinalities in a history with a finite but arbitrary label set. -/
namespace Aloha.Time
open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] {H : History P} {i t : ℕ} {a b c : P}

def people (H : History P) (i : ℕ) := univ.filter (H i)
def arity (H : History P) (i : ℕ) := (people H i).card

@[simp] theorem person : a ∈ people H i ↔ H i a := by simp [people]

theorem single_set : Single H i a ↔ people H i = {a} := by
  rw [Single,Finset.ext_iff]
  simp

theorem Single.arity (p : Single H i a) : Time.arity H i = 1 := by
  rw [Time.arity,single_set.mp p,card_singleton]

theorem of_one (q : arity H i = 1) : ∃ a, Single H i a := by
  obtain ⟨a,h⟩ := card_eq_one.mp q
  exact ⟨a,single_set.mpr h⟩

theorem pair_set : Pair H i a b ↔ a ≠ b ∧ people H i = {a,b} := by
  simp only [Finset.ext_iff,person,mem_insert,mem_singleton]
  exact ⟨fun p => ⟨p.ne,p.mem⟩,fun p => ⟨p.1,p.2⟩⟩

theorem Pair.arity (p : Pair H i a b) : Time.arity H i = 2 := by
  rw [Time.arity,(pair_set.mp p).2]
  simp [p.ne]

theorem of_two (q : arity H i = 2) : ∃ a b, Pair H i a b := by
  obtain ⟨a,b,u,h⟩ := card_eq_two.mp q
  exact ⟨a,b,pair_set.mpr ⟨u,h⟩⟩

theorem pair_here (h : H i a) : arity H i = 2 ↔ ∃ b, Pair H i a b := by
  constructor
  · intro q
    obtain ⟨b,c,p⟩ := of_two q
    rcases (p.mem a).mp h with rfl|rfl
    · exact ⟨_,p⟩
    exact ⟨_,p.flip⟩
  rintro ⟨_,p⟩
  exact p.arity

theorem pair_of_two (e : arity H i = 2) (u : H i a) (v : H i b) (d : a ≠ b) :
    Pair H i a b := by
  obtain ⟨c,p⟩ := (pair_here u).mp e
  have t := ((p.mem _).mp v).resolve_left d.symm
  exact t.symm ▸ p

theorem triple_set : Triple H i a b c ↔
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ people H i = {a,b,c} := by
  simp only [Finset.ext_iff,person,mem_insert,mem_singleton]
  exact ⟨fun p => ⟨p.ab,p.ac,p.bc,p.mem⟩,fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩⟩

theorem Triple.arity (p : Triple H i a b c) : Time.arity H i = 3 := by
  rw [Time.arity,(triple_set.mp p).2.2.2]
  simp [p.ab,p.ac,p.bc]

theorem triple_of_three (e : arity H i = 3) (u : H i a) (v : H i b) (w : H i c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Triple H i a b c := by
  refine triple_set.mpr ⟨ab,ac,bc,eq_of_subset_of_card_le ?_ ?_ |>.symm⟩
  · simp [insert_subset_iff,u,v,w]
  · unfold arity at e
    simp [e,ab,ac,bc]

theorem of_three (q : arity H i = 3) : WasTriple H i := by
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := card_eq_three.mp q
  exact ⟨a,b,c,triple_set.mpr ⟨ab,ac,bc,h⟩⟩

theorem collision_arity : Collision H i ↔ 2 ≤ arity H i := by
  rw [arity,show 2 = 1+1 from rfl,← Nat.lt_iff_add_one_le,one_lt_card]
  simp [Collision]

theorem Cuts.small (p : Cuts H i a b) : arity H i ≤ 2 := by
  obtain ⟨c,d,t⟩ := p.2
  have e : people H i ⊆ {c,d} := fun x g => by simpa using t x (person.mp g)
  exact (card_le_card e).trans (by by_cases h : c = d <;> simp [h])

theorem cuts_pair (e : arity H i = 2) :
    Cuts H i a b ↔ ¬ (H i a ↔ H i b) := by
  refine ⟨fun p => by have := p.1; tauto,fun p => ⟨by tauto,?_⟩⟩
  obtain ⟨x,y,q⟩ := of_two e
  exact ⟨x,y,fun k h => (q.mem k).mp h⟩

theorem fresh_arity : Fresh H t a ↔ ∀ i, i < t → H i a → arity H i ≠ 2 := by
  refine ⟨fun h i l q e => ?_,fun h i b l p => h i l p.left p.arity⟩
  obtain ⟨b,p⟩ := (pair_here q).mp e
  exact h l p

#print axioms fresh_arity
end
end Aloha.Time
