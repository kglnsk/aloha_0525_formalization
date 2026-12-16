import CoreTriple

/-! Any two different charged first members in a triple must be
the two sides of the same active pair. Every old query with empty
exterior contains both of them. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Together
variable (a : A.Together q) (b : A.Together r) (w : A.Valid)
  (c : arity A.H t = 3) (neq : q.a ≠ r.a)
include a b w c neq

theorem same_pair : q.a = r.b ∧ q.b = r.a := by
  obtain ⟨y,h⟩ := triple_extend c a.hits.1 a.hits.2 a.1
  have g : ∃ d, (d = q.a ∨ d = q.b) ∧ (d = r.a ∨ d = r.b) := by
    have e := (h.mem r.a).mp b.hits.1
    have f := (h.mem r.b).mp b.hits.2
    have v := b.1
    by_cases x : r.a = q.a ∨ r.a = q.b
    · exact ⟨_,x,.inl rfl⟩
    exact ⟨r.b,by grind,.inr rfl⟩
  obtain ⟨_,d,e⟩ := g
  exact ((a.active w c).overlap (b.active w c) d e).2.resolve_left (fun f => neq f.1)

theorem core (s : A.Parts z x) (p : A.tape.Catalog t W) : A.loc q.a ∈ (W.window z).core := by
  have ⟨g,eqb⟩ := a.same_pair b w c neq
  have f' := b.hits.1
  rw [← eqb] at f'
  obtain ⟨y,h⟩ := triple_extend c f' a.hits.1 a.1.symm
  by_contra ng
  obtain ⟨i,l,e⟩ := (s.off_core w.2.1 p h.swap).mp ng
  rw [eqb] at e
  exact h.bc (g.trans (b.root.only w.2.1 l e))

theorem core_size (s : A.Parts z x) (p : A.tape.Catalog t W) :
    Poisson.count (W.window z).core x = 2 := by
  obtain ⟨y,h⟩ := triple_extend c a.hits.1 a.hits.2 a.1
  have d := a.core b w c neq s p
  have e := b.core a w c neq.symm s p
  rw [← (a.same_pair b w c neq).2] at e
  have f := (s.off_core w.2.1 p h).mpr a.root.earlier
  rw [s.core_count (W:=W) h,if_pos d,if_pos e,if_neg f]

end Together

def jointSet (A : Frame P K t) :=
  (people A.H t).filter fun u => ∃ q, A.Together q ∧ q.a = u

theorem mem_joint : u ∈ A.jointSet ↔ ∃ q, A.Together q ∧ q.a = u := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨q,a,rfl⟩
  exact mem_filter.mpr ⟨person.mpr a.hits.1,q,a,rfl⟩

theorem joint_total (w : A.Valid) :
    (∑ d ∈ people A.H t, A.joined d) = A.jointSet.card * A.firstAmount := by
  have g : A.jointSet ⊆ people A.H t := filter_subset _ _
  rw [← sum_subset g (f:=A.joined) (fun u _ n =>
    Role.per_off _ _ _ (fun q h e => n (mem_joint.mpr ⟨q,h,e⟩)))]
  exact (sum_congr (g:=fun _ => A.firstAmount) rfl fun _ m => by
    obtain ⟨q,h,rfl⟩ := mem_joint.mp m
    exact h.paid w.2.1).trans (by rw [sum_const,nsmul_eq_mul])

theorem at_most_two (w : A.Valid) (c : arity A.H t = 3) : A.jointSet.card ≤ 2 := by
  rcases A.jointSet.eq_empty_or_nonempty with h|⟨u,h⟩
  · simp [h]
  obtain ⟨q,a,rfl⟩ := mem_joint.mp h
  have g : A.jointSet ⊆ {q.a,q.b} := by
    intro d e
    obtain ⟨r,b,rfl⟩ := mem_joint.mp e
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr fun f => (b.same_pair a w c f).1
  simpa [a.1] using card_le_card g

#print axioms Together.core_size
#print axioms at_most_two

end
end Aloha.Frame
