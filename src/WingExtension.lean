import WingLines

/-! Any multiset meeting both wings is feasible. A triple admits
deletion of its extra point, and within the wings admits a second
distinct deletion. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


theorem Catalog.both_allowed (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0)
    (c : D.covered t z) (g : D.groups t z = {d,e})
    (b : both (D.wing t z d e) (D.wing t z e d) x) : (W.window z).accepts x := by
  intro i
  obtain ⟨j,s,r⟩ := p.word i
  change 2 ≤ Poisson.count (W.collisions i) z + Poisson.count (W.collisions i) x
  rw [← r]
  have u := c j s
  rw [count_outside h] at u
  by_cases n : Poisson.count (D.ask j) z = 1
  · obtain ⟨a,m⟩ := solo_query h s n
    have q : a ∈ D.groups t z := mem_groups.mpr ⟨j,m⟩
    rw [g,mem_insert,mem_singleton] at q
    have v : meets (D.insideSet t z a) x := by
      rcases q with rfl|rfl
      · obtain ⟨k,t,y⟩ := b.1
        exact ⟨k,t,(mem_sdiff.mp y).1⟩
      obtain ⟨k,t,y⟩ := b.2
      exact ⟨k,t,(mem_sdiff.mp y).1⟩
    obtain ⟨k,f,i⟩ := v
    have a : Poisson.count (D.ask j) x ≠ 0 :=
      fun q => no_hit q f ((mem_inside.mp i).2 j m)
    omega
  omega

theorem Catalog.wing_allowed (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0)
    (c : D.covered t z) (g : D.groups t z = {d,e})
    (m : k ∈ D.wing t z d e) (n : l ∈ D.wing t z e d) :
    (W.window z).accepts (k ::ₘ {l}) :=
  p.both_allowed h c g ⟨⟨k,by simp,m⟩,⟨l,by simp,n⟩⟩

#print axioms Catalog.both_allowed

end
end Aloha.Tape


namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  {k l : K} (f : A.tape.ready t z) (g : A.tape.groups t z = {k,l})
  (h : Time.Pair A.H t u v) (b : A.loc v ∈ A.tape.wing t z k l)

include s w p f g

theorem wing_triple (a : both (A.tape.wing t z k l) (A.tape.wing t z l k) x)
    (b : x.card = 3) : A.slotCost W ≤
      if Within (A.tape.wing t z k l ∪ A.tape.wing t z l k) x then initial A.a
      else upper A.a + A.n.G1/2 := by
  obtain ⟨u,v,i,j,r,d,e⟩ := s.wing_labels a
  obtain ⟨y,h⟩ := triple_extend (s.ar.trans b) i j r
  have v0 := (s.triple_fresh w.2.1 p h.cycle.cycle).mpr (p.wing_allowed s.out f.1 g d e)
  split
  next b =>
    rcases mem_union.mp (b _ (s.in_now h.right)) with k|l
    · have u0 := (s.triple_fresh w.2.1 p h.swap).mpr (p.wing_allowed s.out f.1 g k e)
      exact (s.triple_discount w f.1 h.cycle v0 u0).le
    have q := (s.triple_fresh w.2.1 p h.cycle.swap).mpr (p.wing_allowed s.out f.1 g d l)
    exact (s.triple_discount w f.1 h q v0).le
  exact s.triple_single w f.1 h v0

#print axioms wing_triple
end Parts

end
end Aloha.Frame
