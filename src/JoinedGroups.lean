import TwoSides

/-! Two split orders determine two distinct exterior atoms. If a
third group exists then its query, met by both labels, closes now. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z)
  (f : A.Separate q) (g : A.Separate r)
include w f

theorem mates_ne (g : A.Separate r) (h : Time.Pair A.H t q.a r.a) :
    A.loc q.b ≠ A.loc r.b := by
  intro l
  have b := label_unique f.hits.1 f.hits.2 f.root.earlier l
  have y := g.root.pair.flip
  rw [← b] at y
  exact h.ne ((f.reverse w).only r.i.isLt y)

include s c

theorem split_miss (h : Time.Pair A.H t q.a v) :
    A.tape.missed t z (A.loc v) = {A.loc q.b} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨s.old_missed w.2.1 c h f.root.earlier,?_⟩
  intro k a
  obtain ⟨u,rfl,_,i,l,y⟩ := s.missed_old w.2.1 h a
  exact congrArg A.loc (f.root.only w.2.1 l y).symm

include g

theorem joined_close (h : Time.Pair A.H t q.a r.a)
    (a : ¬A.tape.ready t z) : A.grossAt = 2*Price.J := by
  have m := f.origin_group w s
  have n := g.origin_group w s
  have b := mates_ne w f g h
  have ex : ∃ k ∈ A.tape.groups t z, k ≠ A.loc q.b ∧ k ≠ A.loc r.b := by
    by_contra! no
    have e : A.tape.groups t z = {A.loc q.b,A.loc r.b} := by
      ext k
      simp only [mem_insert,mem_singleton]
      exact ⟨fun i => or_iff_not_imp_left.mpr (no k i),by rintro (rfl|rfl) <;> assumption⟩
    apply a
    refine ⟨c,by rw [s.out]; decide,by rw [e]; simp [b],?_⟩
    rw [e]
    simp [f.group_pending,g.group_pending]
  obtain ⟨k,d,l,t'⟩ := ex
  obtain ⟨i,_,cl,_⟩ := s.unused_group w.2.1 h c d
    (by rw [s.split_miss w c g h.flip]; simpa using t')
    (by rw [s.split_miss w c f h]; simpa using l)
  have j : Joining A.H t := ⟨_,_,h,_,_,_,_,f.live w,g.live w,
    (f.reverse w).start.2,(g.reverse w).start.2,
    fun k => f.hits.2 (k.symm ▸ h.right),fun k => g.hits.2 (k.symm ▸ h.left)⟩
  exact j.gross cl A.lengths

#print axioms mates_ne
#print axioms split_miss
#print axioms joined_close
end Parts

end
end Aloha.Frame
