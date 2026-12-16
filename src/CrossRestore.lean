import CrossSource

/-! Blocking every deficient old query suffices to restore the
collision requirements. The new positions are chosen in the current
query and hence preserve old idle and success information. -/
namespace Aloha.Bridge
open Geometry Finset
open scoped Classical
noncomputable section

variable {K : Type} {S T : Finset K} {c : ℝ} {k l : K}

theorem rect_support (p : rect S T c k l ≠ 0) : (k ∈ S ∧ l ∈ T) ∨ (k ∈ T ∧ l ∈ S) := by
  by_contra h
  exact p (by simp [rect,onRect,(not_or.mp h).1,(not_or.mp h).2])

end
end Aloha.Bridge
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

theorem source_support (h : D.crossSource t w n k l z ≠ 0) :
    D.ready t z ∧ D.pending t k ∧ D.pending t l := by
  rw [crossSource] at h
  split at h
  · have u : D.ready t z := by_contra fun a => h (blank_source a)
    obtain ⟨⟨d,e⟩,_,m⟩ := u.order
    rw [source_eq u m] at h
    rcases Bridge.rect_support h with ⟨p,q⟩|⟨p,q⟩ <;>
      exact ⟨u,(mem_outsideSet.mp p).1.1,(mem_outsideSet.mp q).1.1⟩
  contradiction

theorem single_support (h : D.crossSingle t w n k z ≠ 0) :
    D.ready t z ∧ Poisson.count (D.ask t) z = 1 ∧ k ∈ D.ask t ∧
      ∀ d ∈ D.groups t z, k ∈ D.insideSet t z d := by
  have u : D.ready t z := by_contra fun a => h (blank_single a)
  obtain ⟨⟨d,e⟩,_,m⟩ := u.order
  rw [crossSingle_eq u m,Bridge.single] at h
  split at h
  · next p =>
      obtain ⟨a,b⟩ := mem_inter.mp p.2
      refine ⟨u,of_decide_eq_true p.1,(mem_inside.mp a).1,?_⟩
      intro r g
      rw [m] at g
      rcases mem_insert.mp g with f|f
      · exact f.symm ▸ a
      exact (mem_singleton.mp f).symm ▸ b
  contradiction

theorem pair_support (h : D.crossPair t w n k l z ≠ 0) :
    D.ready t z ∧ k ∈ D.ask t ∧ l ∈ D.ask t ∧
      ∀ d ∈ D.groups t z, k ∈ D.insideSet t z d ∨ l ∈ D.insideSet t z d := by
  have u : D.ready t z := by_contra fun a => h (blank_pair a)
  obtain ⟨⟨d,e⟩,_,m⟩ := u.order
  rw [crossPair_eq u m] at h
  have q : (k ∈ D.insideSet t z d ∧ l ∈ D.insideSet t z e) ∨
      (k ∈ D.insideSet t z e ∧ l ∈ D.insideSet t z d) := by
    have r := Bridge.rect_support h
    simp only [Bridge.left,Bridge.right,bridge] at r
    by_cases b : D.oneOther t z
    · simp only [b,if_true,mem_sdiff] at r
      tauto
    simpa only [Bool.eq_false_iff.mpr b,Bool.false_eq_true,if_false] using r
  have a : ∀ v, v ∈ D.insideSet t z d ∨ v ∈ D.insideSet t z e → v ∈ D.ask t :=
    fun v g => g.elim (fun h => (mem_inside.mp h).1) (fun h => (mem_inside.mp h).1)
  refine ⟨u,a k (by tauto),a l (by tauto),?_⟩
  intro r g
  change D.groups t z = {d,e} at m
  rw [m,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl <;> tauto

omit [Fintype K] in
theorem collisions_default (c : D.covered t z) {y : Multiset K}
    (m : ∀ d, ∀ j, D.shortOf t z j d → 0 < Poisson.count (D.ask j) y) :
    D.collisions t (y+z) := by
  intro j s
  rw [count_add]
  by_cases a : Poisson.count (D.ask j) z ≤ 1
  · obtain ⟨d,h⟩ := c.shorter s a
    have := m d j h
    rw [h.2]
    omega
  omega

theorem single_restores (h : D.crossSingle t w n k z ≠ 0) : D.collisions t (k ::ₘ z) := by
  obtain ⟨p,_,_,m⟩ := single_support h
  rw [← Multiset.singleton_add]
  apply collisions_default p.1
  intro d j f
  have := (mem_inside.mp (m d (mem_groups.mpr ⟨j,f⟩))).2 j f
  change 0 < Poisson.count (D.ask j) (k ::ₘ 0)
  rw [count_one,if_pos this]
  omega

theorem pair_restores (h : D.crossPair t w n k l z ≠ 0) :
    D.collisions t (k ::ₘ l ::ₘ z) := by
  obtain ⟨p,_,_,m⟩ := pair_support h
  rw [← Multiset.singleton_add,← Multiset.singleton_add,← add_assoc]
  apply collisions_default p.1
  intro d j f
  rw [count_add]
  change 0 < Poisson.count (D.ask j) (k ::ₘ 0) + Poisson.count (D.ask j) (l ::ₘ 0)
  rw [count_one,count_one]
  rcases m d (mem_groups.mpr ⟨j,f⟩) with a|a <;>
    have g := (mem_inside.mp a).2 j f <;> rw [if_pos g] <;> omega

#print axioms single_restores
#print axioms pair_restores
end
end Aloha.Tape
