import RoleSeparate

/-! The fourth row requires a repeated current pair. The participant
being charged has a distinct exterior partner in a live origin.
A live origin is unique even when this participant is the mate. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}


def Excluded (A : Frame P K t) (q : Role P t) :=
  q.a ≠ q.b ∧ A.tape.excluded t q.i (A.loc q.a) (A.loc q.b) (A.rest q)

namespace Excluded
variable (p : A.Excluded q)
include p

theorem hits : ¬A.H t q.a ∧ A.H t q.b :=
  ⟨(mem_sdiff.mp (mem_sdiff.mp p.2.2.1).1).2,(mem_inter.mp p.2.2.2).2⟩

theorem root : A.Rooted q :=
  ⟨p.1,p.2.1.2.2.1,A.tape.rect_sub (mem_sdiff.mp (mem_sdiff.mp p.2.2.1).1).1,
    (mem_inter.mp p.2.2.2).1⟩

theorem live (v : A.Valid) : Live A.H t q.i q.a q.b :=
  (v.2.1.active (v.1.mono (Nat.le_succ _)) p.1).mp p.2.active

theorem unique (v : A.Valid) (h : A.Excluded r) (g : q.b = r.b) : q = r := by
  obtain ⟨i,e⟩ := (p.live v).overlap (h.live v) (.inr rfl) (.inr g)
  rcases e with ⟨u,w⟩|⟨u,_⟩
  · exact Role.ext (Fin.ext i) u w
  exact False.elim (p.1 (u.trans g.symm))

theorem outside : ∃ d, Earlier A.H t q.b d ∧ ¬A.H t d :=
  ⟨_,p.root.earlier.flip,p.hits.1⟩

theorem failed (v : A.Valid) :
    ∃ i, A.tape.Seen t i ∧ Poisson.count (A.tape.ask i) (A.rest q) = 1 ∧
      Poisson.count (A.tape.ask i \ A.B) (A.rest q) = 0 ∧ ¬A.H i q.a := by
  obtain ⟨a,b⟩ := mem_sdiff.mp p.2.2.1
  have g : ¬A.tape.tight t (A.loc q.a) (A.rest q) :=
    fun m => b ((A.tape.band_T t _ v.1).mpr ⟨(mem_sdiff.mp a).1,p.hits.1,m⟩)
  unfold Tape.tight at g
  push Not at g
  exact g

theorem repeated (v : A.Valid) : ∃ u, Time.Pair A.H t q.b u ∧ Earlier A.H t q.b u := by
  obtain ⟨i,h,r,g,z⟩ := p.failed v
  have f : A.H i q.b := A.tape.mem_S.mp p.root.support _ h r.le
  have w : arity A.H i = 2 := by rw [A.role_count p.1,if_pos f,if_neg z,r]
  obtain ⟨u,e⟩ := (pair_here f).mp w
  have n : u ≠ q.a := fun a => z (a ▸ e.right)
  have a : A.loc u ∈ A.rest q := A.rest_mem.mpr ⟨u,n,e.ne.symm,rfl⟩
  have m : A.H t u := by_contra fun b => Tape.no_hit g a (mem_sdiff.mpr ⟨e.right,b⟩)
  have y := A.role_count p.1 t
  rw [if_pos p.hits.2,if_neg p.hits.1] at y
  have l : Poisson.count (A.tape.ask t) (A.rest q) ≤ 1 := p.2.1.2.2.2
  have j := collision_arity.mp (show Collision A.H t from ⟨_,_,p.hits.2,m,e.ne⟩)
  exact ⟨u,pair_of_two (by omega) p.hits.2 m e.ne,i,h.1,e⟩

theorem cost : Role.eval A.loc (fun i => A.tape.fourthRow t i) q = delta*Matrix.tauMax := by
  rw [Role.eval,if_pos p.1,Tape.fourthRow,if_pos p.2]

#print axioms repeated
#print axioms unique
end Excluded

end
end Aloha.Frame
