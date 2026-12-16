import CrossRate

/-! When there are no other participants in the current query, each
successful assignment costs exactly one rate. Two assignments are
possible precisely when both occurrences belong to E. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (h : Poisson.count (D.ask t) z = 0) (u : D.ready t z)
  (m : D.groups t z = {d,e}) (a : 0 < len w (D.ask t)) (wn : 0 ≤ w) (b : Basic n)

include h u m in
theorem empty_rect (w : K → ℝ) (n : Profile) (k l : K) :
    D.crossPair t w n k l z = Bridge.rect (D.insideSet t z d) (D.insideSet t z e)
      (max (D.rate t w n z d e) 0 / 2) k l := by
  rw [crossPair_eq u m]
  simp [Bridge.target,Bridge.left,Bridge.right,Bridge.chi,bridge,oneOther,h,rate]

include h u m a wn b in
theorem empty_assign (k l : K) : 2*D.crossPair t w n k l z =
    (if k ∈ D.insideSet t z d ∧ l ∈ D.insideSet t z e then D.rate t w n z d e else 0) +
    (if k ∈ D.insideSet t z e ∧ l ∈ D.insideSet t z d then D.rate t w n z d e else 0) := by
  rw [empty_rect h u m,max_eq_left (rate_nn a wn b z d e),Bridge.rect,onRect,onRect]
  split_ifs <;> ring

include h u m a wn b in
theorem Catalog.two_rates (p : D.Catalog t W) (s : k ∈ (W.window z).E) (r : l ∈ (W.window z).E)
    (i : k ∈ D.ask t) (j : l ∈ D.ask t) :
    2*D.crossPair t w n k l z = 2*D.rate t w n z d e := by
  have f := fun v => p.subset_inside v (mem_inter.mpr ⟨s,i⟩)
  have g := fun v => p.subset_inside v (mem_inter.mpr ⟨r,j⟩)
  rw [empty_assign h u m a wn b,if_pos ⟨f d,g e⟩,if_pos ⟨f e,g d⟩,two_mul]

include h u m a wn b in
theorem Catalog.one_rate (p : D.Catalog t W) (o : ¬ (k ∈ (W.window z).E ∧ l ∈ (W.window z).E)) :
    2*D.crossPair t w n k l z ≤ D.rate t w n z d e := by
  have f (v : K) (f : v ∈ D.insideSet t z d) (g : v ∈ D.insideSet t z e) :
      v ∈ (W.window z).E := by
    have q := mem_inter.mpr ⟨f,g⟩
    rw [p.both_inside h u.1 m] at q
    exact (mem_inter.mp q).1
  rw [empty_assign h u m a wn b]
  split_ifs with x y
  · exact False.elim (o ⟨f _ x.1 y.1,f _ y.2 x.2⟩)
  · simp
  · simp
  simpa only [add_zero] using rate_nn a wn b z d e

include h in
theorem empty_few (s : D.crossPair t w n k l z ≠ 0) :
    (D.missed t z k).card ≤ 1 := by
  have r := (pair_support s).1
  obtain ⟨⟨d,e⟩,_,p⟩ := r.order
  rw [empty_rect h r p] at s
  have v := Bridge.rect_support s
  suffices g : ∃ f ∈ D.groups t z, f ∉ D.missed t z k by
    obtain ⟨f,a,b⟩ := g
    have d := card_lt_card (show D.missed t z k ⊂ D.groups t z from
      ⟨D.groups_sub _ _ _,fun i => b (i a)⟩)
    rw [r.2.2.1] at d
    omega
  rw [p]
  rcases v with v|v
  · exact ⟨d,mem_insert_self _ _,fun i => (mem_missed.mp i).2 v.1⟩
  exact ⟨e,mem_insert_of_mem (mem_singleton_self _),fun i => (mem_missed.mp i).2 v.1⟩

#print axioms Catalog.two_rates
#print axioms Catalog.one_rate
#print axioms empty_few

end
end Aloha.Tape
