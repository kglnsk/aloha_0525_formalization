import CloudLabels

/-! A deletion removes one labelled occurrence. The remaining labels
may be numbered arbitrarily. -/
namespace Aloha.Time
open Finset Poisson
open scoped Classical
noncomputable section

variable {P Q K : Type} {v b : P} {x y z : Q}
  {H : History P} {G : History Q} {t i : ℕ}

structure Erasure (H : History P) (G : History Q) (v : P) where
  up : Q → P
  inj : Function.Injective up
  kept : ∀ x, up x ≠ v
  lift : ∀ a, a ≠ v → ∃ x, up x = a
  mem : ∀ i x, H i (up x) ↔ G i x

namespace Erasure

theorem exists_cloud [Fintype P] [Fintype Q] (D : Tape K)
    {loc : P → K} {pos : Q → K} (h : cloud (univ.erase v) loc = cloud univ pos) :
    Nonempty (Erasure (D.history loc) (D.history pos) v) := by
  obtain ⟨f,n,e,m⟩ := part_labels h
  exact ⟨⟨f,n,fun x => (mem_erase.mp ((m _).mp ⟨x,rfl⟩)).1,
    fun a g => (m a).mpr (mem_erase.mpr ⟨g,mem_univ _⟩),
    fun i x => by simp [Tape.history,e]⟩⟩

variable (R : Erasure H G v)

theorem keep_pair (p : Pair H i (R.up x) (R.up y)) : Pair G i x y := by
  refine ⟨fun e => p.ne (congrArg R.up e),?_⟩
  intro a
  rw [← R.mem,p.mem,R.inj.eq_iff,R.inj.eq_iff]

theorem keep_triple (p : Triple H i (R.up x) (R.up y) (R.up z)) : Triple G i x y z := by
  refine ⟨fun e => p.ab (congrArg R.up e),fun e => p.ac (congrArg R.up e),
    fun e => p.bc (congrArg R.up e),?_⟩
  intro a
  rw [← R.mem,p.mem,R.inj.eq_iff,R.inj.eq_iff,R.inj.eq_iff]

theorem new_pair (p : Triple H i (R.up x) (R.up y) v) : Pair G i x y := by
  refine ⟨fun e => p.ab (congrArg R.up e),?_⟩
  intro a
  simp [← R.mem,p.mem,R.inj.eq_iff,R.kept]

theorem restore_pair (p : Pair G i x y) (o : ¬ H i v) : Pair H i (R.up x) (R.up y) := by
  refine ⟨fun e => p.ne (R.inj e),?_⟩
  intro a
  by_cases e : a = v
  · subst a
    simp [o,(R.kept x).symm,(R.kept y).symm]
  obtain ⟨w,rfl⟩ := R.lift a e
  rw [R.mem,p.mem,R.inj.eq_iff,R.inj.eq_iff]

theorem restore_triple (p : Pair G i x y) (o : H i v) : Triple H i (R.up x) (R.up y) v := by
  refine ⟨fun e => p.ne (R.inj e),R.kept _,R.kept _,?_⟩
  intro a
  by_cases e : a = v
  · subst a
    simp [o]
  obtain ⟨w,rfl⟩ := R.lift a e
  simp [R.mem,p.mem,R.inj.eq_iff,R.kept]

theorem keep_earlier (p : Earlier H t (R.up x) (R.up y)) : Earlier G t x y := by
  obtain ⟨k,l,m⟩ := p
  exact ⟨k,l,R.keep_pair m⟩

theorem must_hit (f : Fresh H t (R.up x)) (l : i < t) (p : Pair G i x y) : H i v :=
  by_contra fun n => f l (R.restore_pair p n)

theorem fresh (f : Fresh H t v) (g : Fresh G t x) : Fresh H t (R.up x) := by
  intro j b l p
  have n : b ≠ v := fun e => f l (e ▸ p.flip)
  obtain ⟨a,rfl⟩ := R.lift b n
  exact g l (R.keep_pair p)

include R in
theorem keep_busy (f : Fresh H t v) (l : i < t) (p : Collision H i) : Collision G i := by
  by_contra n
  have one : ∃ x, G i x := by
    obtain ⟨a,b,ha,hb,d⟩ := p
    by_cases av : a = v
    · obtain ⟨y,rfl⟩ := R.lift b (by grind)
      exact ⟨y,(R.mem _ _).mp hb⟩
    obtain ⟨x,rfl⟩ := R.lift a av
    exact ⟨x,(R.mem _ _).mp ha⟩
  obtain ⟨x,hx⟩ := one
  have s := collision_or_single hx n
  have hit : H i v := by
    by_contra o
    have solo : ∀ b, H i b → b = R.up x := by
      intro b hb
      obtain ⟨y,rfl⟩ := R.lift b (fun e => o (e ▸ hb))
      exact congrArg R.up ((s y).mp ((R.mem _ _).mp hb))
    obtain ⟨a,b,ha,hb,d⟩ := p
    exact d ((solo _ ha).trans (solo _ hb).symm)
  apply f l (b:=R.up x)
  refine ⟨(R.kept x).symm,?_⟩
  intro b
  by_cases e : b = v
  · simp [e,hit]
  obtain ⟨y,rfl⟩ := R.lift b e
  simp [R.mem,s y,R.inj.eq_iff,R.kept]

#print axioms keep_busy
#print axioms exists_cloud
end Erasure
end
end Aloha.Time
