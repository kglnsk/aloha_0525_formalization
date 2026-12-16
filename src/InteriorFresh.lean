import InteriorTriple

/-! Deleting a specified label is admissible exactly when it has
never appeared in an exact pair. This works also at repeated atoms. -/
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
include s m p


omit [Fintype K] in
theorem accepts : (W.window z).accepts x := by
  intro i
  obtain ⟨j,h,g⟩ := p.word i
  change 2 ≤ Poisson.count (W.collisions i) z + Poisson.count (W.collisions i) x
  rw [← g,← count_add,← s.all]
  exact (m _ h.1).mp h.2

omit [Fintype K] in
theorem deletable {f : Multiset K} (e : x = A.loc u ::ₘ f) :
    Fresh A.H t u ↔ (W.window z).accepts f := by
  have g := s.accepts m p
  rw [e] at g
  rw [fresh_arity,(W.window z).deletable _ _ g,← e]
  constructor
  · intro q i b
    obtain ⟨j,h,r⟩ := p.word i
    change A.loc u ∈ W.collisions i at b
    change Poisson.count (W.collisions i) z + Poisson.count (W.collisions i) x ≠ 2
    rw [← r,← s.total]
    exact q j h.1 (show A.loc u ∈ A.tape.ask j from r.symm ▸ b)
  intro q i l h v
  obtain ⟨j,r⟩ := p.tape i (m.seen_of_pair l ((pair_here h).mp v).choose_spec)
  have f : A.loc u ∈ A.tape.ask i := h
  have a : Poisson.count (W.collisions j) z + Poisson.count (W.collisions j) x ≠ 2 :=
    q j (show A.loc u ∈ W.collisions j from r.symm ▸ f)
  rw [r,← s.total,v] at a
  exact a rfl

omit [Fintype K] in
theorem all_fresh (q : (W.window z).unrestricted) (h : A.H t u) : Fresh A.H t u := by
  obtain ⟨f,e⟩ := Multiset.exists_cons_of_mem (s.in_now h)
  exact (s.deletable m p e).mpr ((W.window z).free q _)

omit [Fintype K] in
theorem one_fresh (h : Single A.H t u) :
    Fresh A.H t u ↔ (W.window z).unrestricted :=
  (s.deletable m p (f:=0) (u:=u) (s.single h)).trans (W.window z).idle

theorem pair_fresh (h : Time.Pair A.H t u v) :
    Fresh A.H t u ↔ A.loc v ∈ (W.window z).E :=
  (s.deletable m p (s.pair h)).trans (W.window z).memE.symm

omit [Fintype K] in
theorem triple_fresh (h : Time.Triple A.H t u v y) :
    Fresh A.H t u ↔ (W.window z).accepts (A.loc v ::ₘ {A.loc y}) :=
  s.deletable m p (s.triple h)

theorem meets_fresh (h : Time.Triple A.H t u v y) (a : A.loc y ∈ (W.window z).E) :
    Fresh A.H t u ∧ Fresh A.H t v := by
  have g (k : K) : (W.window z).accepts (k ::ₘ {A.loc y}) :=
    (W.window z).includes ⟨_,Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _),a⟩
  exact ⟨(s.triple_fresh m p h).mpr (g _),(s.triple_fresh m p h.cycle.swap).mpr (g _)⟩

omit [Fintype K] in
theorem repeats (h : Time.Pair A.H t u v) (q : (W.window z).emptyOld) :
    Earlier A.H t u v := by
  obtain ⟨i,r⟩ := q
  obtain ⟨j,b,e⟩ := p.word i
  change Poisson.count (W.collisions i) z = 0 at r
  have g := ((W.window z).at_two _ _).mp ((s.pair h) ▸ s.accepts m p)
  obtain ⟨c,d⟩ := g.1 i r
  change A.loc u ∈ W.collisions i at c
  change A.loc v ∈ W.collisions i at d
  rw [← e] at r c d
  refine ⟨j,b.1,pair_of_two ?_ c d h.ne⟩
  rw [s.total,s.pair h,r]
  change 0+Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ 0) = _
  rw [count_one,count_one,count_zero,if_pos c,if_pos d]

#print axioms deletable
#print axioms repeats
end Parts

end
end Aloha.Frame
