import RoleCategory

/-! A group missed by neither member pays for an actual closing.
This also covers the case of two missed pending groups and a
delivered exterior label. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

namespace Parts
variable (s : A.Parts z x)
include s


variable (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
include m h

theorem triple_group (l : i < t) (r : Time.Triple A.H i d u v) :
    A.loc d ∈ A.tape.groups t z := by
  have n : ¬A.H t d := fun a => (not_or_intro r.ab r.ac) ((h.mem d).mp a)
  have f : A.loc u ∈ A.tape.ask i := r.mid
  have b : A.loc v ∈ A.tape.ask i := r.right
  have g : Poisson.count (A.tape.ask i) z = 1 := by
    have e := (s.total i).symm.trans r.arity
    rw [s.pair h] at e
    change Poisson.count _ z + Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ 0) = 3 at e
    rw [count_one,count_one,count_zero,if_pos f,if_pos b] at e
    omega
  have y : A.tape.Seen t i :=
    ⟨l,(m.busy_iff l).mpr (collision_arity.mpr (by rw [r.arity]; decide))⟩
  exact Tape.mem_groups.mpr ⟨i,⟨y,s.not_now n,mem_sdiff.mpr ⟨r.left,n⟩,
    (Tape.count_outside s.out i).trans g⟩,g⟩

theorem few_missed (n : ¬Multiple A.H t u) : (A.tape.missed t z (A.loc v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro k a l b
  obtain ⟨d,rfl,_,q⟩ := s.missed_old m h a
  obtain ⟨e,rfl,_,r⟩ := s.missed_old m h b
  exact congrArg A.loc (by_contra fun neq => n ⟨d,e,q,r,neq⟩)

theorem fresh_misses (n : Fresh A.H t v) : A.tape.missed t z (A.loc u) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro k a
  obtain ⟨_,_,_,q⟩ := s.missed_old m h.flip a
  exact n.earlier q

variable (c : A.tape.covered t z) (fr : Fresh A.H t v)
include c fr

theorem absent_closing (n : ¬(closings A.H t).Nonempty) :
    A.tape.groups t z = A.tape.missed t z (A.loc v) := by
  refine Subset.antisymm ?_ (A.tape.groups_sub _ _ _)
  intro k a
  by_contra ng
  obtain ⟨i,_,f,_⟩ := s.unused_group m h c a (by rw [s.fresh_misses m h fr]; simp) ng
  exact n ⟨i,mem_closings.mpr f⟩

theorem several_close (n : ¬Multiple A.H t u) (b : 2 ≤ (A.tape.groups t z).card) :
    (closings A.H t).Nonempty := by
  by_contra e
  rw [s.absent_closing m h c fr e] at b
  have := s.few_missed m h n
  omega

theorem missed_close (a : A.tape.missingTwo t z (A.loc v)) (r : ¬A.tape.ready t z) :
    (closings A.H t).Nonempty := by
  by_contra e
  have q := s.absent_closing m h c fr e
  apply r
  rw [Tape.ready,q]
  exact ⟨c,s.out.trans_le (by decide),a.2⟩

#print axioms several_close
#print axioms missed_close
end Parts

end
end Aloha.Frame
