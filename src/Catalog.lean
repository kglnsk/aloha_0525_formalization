import GroupMiss

/-! A public word and a chronological record list exactly the same
collision queries. This extra record of the masks allows even redundant
old conditions to be compared individually. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

structure Catalog (D : Tape K) (t : ℕ) (W : Reference.Word K J I) : Prop where
  word : ∀ i, ∃ j, D.Seen t j ∧ D.ask j = W.collisions i
  tape : ∀ j, D.Seen t j → ∃ i, W.collisions i = D.ask j

namespace Catalog
variable (p : D.Catalog t W)

omit [Fintype K] in
theorem start (D : Tape K) : D.Catalog 0 (Reference.Word.empty K) := by
  constructor
  · intro i
    exact i.elim
  intro j u
  exact False.elim (Nat.not_lt_zero _ u.1)

include p

omit [Fintype K] in
theorem clear {J' : Type} {W' : Reference.Word K J' I} (e : W'.collisions = W.collisions)
    (n : ¬ D.busy t) : D.Catalog (t+1) W' := by
  constructor
  · intro i
    obtain ⟨j,h,g⟩ := p.word i
    exact ⟨j,⟨Nat.lt_succ_of_lt h.1,h.2⟩,by rw [e,g]⟩
  intro j h
  have a : j ≠ t := fun k => n (k ▸ h.2)
  rw [e]
  exact p.tape j ⟨lt_of_le_of_ne (Nat.le_of_lt_succ h.1) a,h.2⟩

omit [Fintype K] in
theorem collide (a : D.busy t) (v : ℝ) :
    D.Catalog (t+1) (W.collide (D.ask t) v) := by
  constructor
  · rintro (_|i)
    · exact ⟨t,⟨Nat.lt_succ_self _,a⟩,rfl⟩
    obtain ⟨j,h,g⟩ := p.word i
    exact ⟨j,⟨Nat.lt_succ_of_lt h.1,h.2⟩,g⟩
  intro j h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h.1) with l|rfl
  · obtain ⟨i,g⟩ := p.tape j ⟨l,h.2⟩
    exact ⟨some i,g⟩
  exact ⟨none,rfl⟩

omit [Fintype K] in
theorem each (f : Finset K → Prop) :
    (∀ i, f (W.collisions i)) ↔ ∀ j, D.Seen t j → f (D.ask j) := by
  constructor
  · intro h j u
    obtain ⟨i,g⟩ := p.tape j u
    exact g ▸ h i
  intro h i
  obtain ⟨j,u,g⟩ := p.word i
  exact g ▸ h j u

omit [Fintype K] in
theorem free : (W.window z).unrestricted ↔
    ∀ j, D.Seen t j → 2 ≤ Poisson.count (D.ask j) z :=
  p.each (fun S => 2 ≤ Poisson.count S z)

omit [Fintype K] in
theorem covered (h : Poisson.count (D.ask t) z = 0) :
    ¬(W.window z).emptyOld ↔ D.covered t z := by
  simp only [Window.emptyOld,Reference.Word.window,not_exists,Tape.covered,count_outside h,
    Nat.pos_iff_ne_zero]
  exact p.each (fun S => Poisson.count S z ≠ 0)

theorem memE {k : K} :
    k ∈ (W.window z).E ↔ ¬ (W.window z).emptyOld ∧
      ∀ j, D.Seen t j → Poisson.count (D.ask j) z = 1 → k ∈ D.ask j := by
  rw [Window.memE,Window.at_one]
  exact and_congr_right (fun _ => p.each (fun S => Poisson.count S z = 1 → k ∈ S))

theorem memCore {k : K} :
    k ∈ (W.window z).core ↔ ∀ j, D.Seen t j → Poisson.count (D.ask j) z = 0 → k ∈ D.ask j :=
  (W.window z).memCore.trans (p.each (fun S => Poisson.count S z = 0 → k ∈ S))

theorem no_miss (h : Poisson.count (D.ask t) z = 0) (c : D.covered t z) (a : k ∈ D.ask t) :
    k ∈ (W.window z).E ↔ D.missed t z k = ∅ := by
  rw [p.memE,and_iff_right ((p.covered h).mpr c),eq_empty_iff_forall_notMem]
  constructor
  · intro f d b
    obtain ⟨j,g,u⟩ := (missed_iff a).mp b
    exact u (f j g.1.1 g.2)
  intro n j s f
  obtain ⟨d,r⟩ := solo_query h s f
  exact by_contra fun v => n d ((missed_iff a).mpr ⟨j,r,v⟩)

theorem subset_inside (d : K) :
    (W.window z).E ∩ D.ask t ⊆ D.insideSet t z d := by
  intro a b
  obtain ⟨q,f⟩ := mem_inter.mp b
  exact mem_inside.mpr ⟨f,fun j g => (p.memE.mp q).2 j g.1.1 g.2⟩

theorem both_inside (h : Poisson.count (D.ask t) z = 0) (c : D.covered t z)
    (m : D.groups t z = {d,e}) :
    D.insideSet t z d ∩ D.insideSet t z e = (W.window z).E ∩ D.ask t := by
  refine Subset.antisymm ?_ (subset_inter (p.subset_inside _) (p.subset_inside _))
  intro k a
  obtain ⟨u,v⟩ := mem_inter.mp a
  have b := (mem_inside.mp u).1
  refine mem_inter.mpr ⟨(p.no_miss h c b).mpr ?_,b⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro r w
  have n := mem_missed.mp w
  have f := n.1
  rw [m,mem_insert,mem_singleton] at f
  rcases f with rfl|rfl
  · exact n.2 u
  exact n.2 v

#print axioms both_inside
end Catalog
end
end Aloha.Tape
