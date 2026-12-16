import CrossRestore

/-! Compare insertion integrals pointwise in the reduced population.
Only the idle and success information remains after both deletions.
The proposed replacements supply the missing old collisions. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (p : D.Represents t W) (c : D.Clean (t+1))

include p in
theorem Represents.locked (a : D.pending t k) : W.Locked (k ::ₘ z) ↔ W.Locked z := by
  have u := D.memU.mpr a
  have e : k ∉ W.idle := fun e => disjoint_left.mp p.region.1 u e
  have f : ∀ j, k ∉ W.success j := fun j e => disjoint_left.mp (p.region.2 j) u e
  simp only [Reference.Word.Locked,Reference.Word.Cleared,count_one,if_neg e,if_neg (f _),add_zero]

include p in
theorem source_locked (h : D.crossSource t w n k l z ≠ 0) (m : W.TrueWord (k ::ₘ l ::ₘ z)) :
    W.Locked z := by
  obtain ⟨_,u,f⟩ := source_support h
  exact (p.locked f).mp ((p.locked u).mp ⟨m.1,m.2.1⟩)

include p c in
theorem pair_actual (h : D.crossPair t w n k l z ≠ 0) (m : W.Locked z) :
    W.TrueWord (k ::ₘ l ::ₘ z) := by
  obtain ⟨_,u,f,_⟩ := pair_support h
  have a := (p.locked (c.queried f (Nat.lt_succ_self _))).mpr m
  exact (p.pending_true (c.queried u (Nat.lt_succ_self _))).mpr ⟨a.1,a.2,pair_restores h⟩

include p c in
theorem single_actual (h : D.crossSingle t w n k z ≠ 0) (m : W.Locked z) :
    W.TrueWord (k ::ₘ z) := by
  obtain ⟨_,_,u,_⟩ := single_support h
  exact (p.pending_true (c.queried u (Nat.lt_succ_self _))).mpr ⟨m.1,m.2,single_restores h⟩

theorem shape_inside (D : Tape K) (t : ℕ) (z : Multiset K) :
    (D.shape t z).U ∪ (D.shape t z).V ⊆ D.ask t := by
  rw [shape]
  split
  · exact union_subset (D.inside_sub _ _ _) (D.inside_sub _ _ _)
  simp [blank]

include p c in
theorem Represents.cross_point (wn : 0 ≤ w) (n : Profile) (z : Multiset K) :
    (∑ k, w k * ∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossSource t w n k l z)) ≤
      (∑ k, w k * ∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossPair t w n k l z)) +
      ∑ k, w k * (ind W.TrueWord (k ::ₘ z) * D.crossSingle t w n k z) := by
  by_cases u : W.Locked z
  · have a (k l : K) :
        ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossPair t w n k l z = D.crossPair t w n k l z := by
      by_cases e : D.crossPair t w n k l z = 0
      · simp [e]
      simp [ind,pair_actual p c e u]
    have b (k : K) :
        ind W.TrueWord (k ::ₘ z) * D.crossSingle t w n k z = D.crossSingle t w n k z := by
      by_cases e : D.crossSingle t w n k z = 0
      · simp [e]
      simp [ind,single_actual p c e u]
    simp_rw [a,b]
    refine le_trans ?_
      ((D.shape t z).areas (len w (D.ask t)) n wn (len_le wn (D.shape_inside t z)))
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (wn l)) (wn k)
    unfold ind crossSource
    split_ifs <;> simp only [one_mul,zero_mul,le_refl]
    all_goals exact Bridge.source_nn _ _ _ _ wn _ _
  have g (k l : K) :
      ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossSource t w n k l z = 0 := by
    by_cases h : D.crossSource t w n k l z = 0
    · simp [h]
    simp [ind,show ¬W.TrueWord (k ::ₘ l ::ₘ z) from mt (source_locked p h) u]
  simp only [g,mul_zero,sum_const_zero]
  exact add_nonneg
    (sum_nonneg fun k _ => mul_nonneg (wn k) (sum_nonneg fun l _ =>
      mul_nonneg (wn l) (mul_nonneg (ind_nn _ _) (Bridge.target_nn _ _ _ _ _ _))))
    (sum_nonneg fun k _ => mul_nonneg (wn k)
      (mul_nonneg (ind_nn _ _) (Bridge.single_nn _ _ _ _ (len_nn wn _) _)))

#print axioms Represents.cross_point
end
end Aloha.Tape
