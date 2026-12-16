import CrossOne

/-! For each choice of the background point at most one assignment
works. A private requirement is a slot whose only interior participant
among the three is the first argument. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {j : K}

def privateTo (D : Tape K) (t : ℕ) (z : Multiset K) (k l j d : K) :=
  ∃ i, D.shortOf t z i d ∧ k ∈ D.ask i ∧ l ∉ D.ask i ∧ j ∉ D.ask i

omit [Fintype K] in
theorem privateTo.swap (v : D.privateTo t z k l j d) : D.privateTo t z k j l d := by
  obtain ⟨i,u,x,y,f⟩ := v
  exact ⟨i,u,x,f,y⟩

theorem privateTo.missed (v : D.privateTo t z k l j d) (s : l ∈ D.ask t) :
    d ∈ D.missed t z l := by
  obtain ⟨i,u,_,y,_⟩ := v
  exact (missed_iff s).mpr ⟨i,u,y⟩

omit [Fintype K] in
theorem wing_private (s : j ∈ D.ask t) (u : k ∈ D.wing t (j ::ₘ z) d e)
    (v : l ∈ D.wing t (j ::ₘ z) e d) : D.privateTo t z k l j d := by
  have g := (mem_sdiff.mp v).2
  rw [mem_inside,and_iff_right (D.wing_sub _ _ _ _ v)] at g
  push Not at g
  obtain ⟨i,x,y⟩ := g
  obtain ⟨m,n⟩ := (shortOf_add s).mp x
  exact ⟨i,m,(mem_inside.mp (mem_sdiff.mp u).1).2 i x,y,n⟩

theorem busy_rect (h : Poisson.count (D.ask t) x = 1) (u : D.ready t x)
    (m : D.groups t x = {d,e}) (w : K → ℝ) (n : Profile) (k l : K) :
    D.crossPair t w n k l x = Bridge.rect (D.wing t x d e) (D.wing t x e d)
      (max (n.G1/2) 0 / 2) k l := by
  rw [crossPair_eq u m]
  simp [Bridge.target,Bridge.left,Bridge.right,Bridge.chi,bridge,oneOther,h,wing]

theorem busy_amount (b : Basic n) (h : Poisson.count (D.ask t) x = 1)
    (v : D.crossPair t w n k l x ≠ 0) : 2*D.crossPair t w n k l x = n.G1/2 := by
  have r := (pair_support v).1
  obtain ⟨⟨d,e⟩,_,p⟩ := r.order
  have a : 0 ≤ n.G1/2 := div_nonneg b.G1_nn (by norm_num)
  rw [busy_rect h r p,max_eq_left a] at v ⊢
  have g := Bridge.rect_support v
  have f := disjoint_left.mp (show Disjoint (D.wing t x d e) (D.wing t x e d) from
    disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (mem_sdiff.mp n).1)
  rcases g with ⟨u,i⟩|⟨u,i⟩
  · simp only [Bridge.rect,onRect,if_pos (And.intro u i),if_neg (not_and.mpr fun z => (f u z).elim)]
    ring
  simp only [Bridge.rect,onRect,if_pos (And.intro u i),if_neg (not_and.mpr fun z => (f z u).elim)]
  ring

theorem busy_le (b : Basic n) (h : Poisson.count (D.ask t) z = 0) (s : j ∈ D.ask t)
    (w : K → ℝ) (k l : K) : 2*D.crossPair t w n k l (j ::ₘ z) ≤ n.G1/2 := by
  by_cases v : D.crossPair t w n k l (j ::ₘ z) = 0
  · rw [v,mul_zero]
    exact div_nonneg b.G1_nn (by norm_num)
  exact (busy_amount b (by rw [count_one,h,if_pos s]) v).le

theorem triple_le (b : Basic n) (h : Poisson.count (D.ask t) z = 0)
    (i : k ∈ D.ask t) (g : l ∈ D.ask t) (s : j ∈ D.ask t) (w : K → ℝ) :
    D.crossBill t w n (k ::ₘ l ::ₘ j ::ₘ z) ≤ 3*n.G1/2 := by
  rw [triple_cross h i g s]
  linarith only [busy_le b h s w k l,busy_le b h g w k j,busy_le b h i w l j]

#print axioms triple_le

end
end Aloha.Tape
