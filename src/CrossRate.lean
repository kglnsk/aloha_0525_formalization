import CrossExpand

/-! The two wings are the portions of each group core outside the
other one. Their lengths, together with the common length, determine
the price of each successful orientation. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (D t)

def wing (z : Multiset K) (d e : K) := D.insideSet t z d \ D.insideSet t z e

def rate (w : K → ℝ) (n : Profile) (z : Multiset K) (d e : K) :=
  (n.G0-Scalar.dotG (len w (D.ask t)) n*
    ((len w (D.insideSet t z d)+len w (D.insideSet t z e))/2))/2

omit [Fintype K] in
theorem wing_sub (z : Multiset K) (d e : K) : D.wing t z d e ⊆ D.ask t :=
  Subset.trans sdiff_subset (D.inside_sub _ _ _)

omit [Fintype K] in
theorem wing_sum (w : K → ℝ) (z : Multiset K) (d e : K) :
    len w (D.insideSet t z d) = len (part w (D.ask t)) (D.wing t z d e) +
    len w (D.insideSet t z d ∩ D.insideSet t z e) := by
  rw [len_part_of w (D.wing_sub _ _ _ _)]
  exact len_parts w _ _

omit [Fintype K] in
theorem rate_swap (w : K → ℝ) (n : Profile) (z : Multiset K) (d e : K) :
    D.rate t w n z d e = D.rate t w n z e d := by
  simp only [rate,add_comm]

variable {D t}
theorem Catalog.classes (p : D.Catalog t W) (z : Multiset K) (d e : K) :
    Classes (W.window z).E (D.wing t z d e) (D.wing t z e d) := by
  have g (a b : K) : D.wing t z a b ⊆ (W.window z).Eᶜ := by
    intro k s
    obtain ⟨x,y⟩ := mem_sdiff.mp s
    exact mem_compl.mpr (fun u => y (p.subset_inside _ (mem_inter.mpr ⟨u,(mem_inside.mp x).1⟩)))
  exact ⟨g d e,g e d,disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1⟩

theorem Catalog.rate_eq (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0)
    (c : D.covered t z) (m : D.groups t z = {d,e}) (w : K → ℝ) (n : Profile) :
    D.rate t w n z d e = Poisson.chi (len w (D.ask t))
      (len (part w (D.ask t)) (W.window z).E) (len (part w (D.ask t)) (D.wing t z d e))
      (len (part w (D.ask t)) (D.wing t z e d)) n := by
  rw [rate,D.wing_sum t w z d e,D.wing_sum t w z e d,
    inter_comm (D.insideSet t z e),p.both_inside h c m,Poisson.chi,
    len_part w (D.ask t) (W.window z).E]
  ring

omit [Fintype K] in
theorem rate_nn (a : 0 < len w (D.ask t)) (wn : 0 ≤ w) (b : Basic n) (z : Multiset K)
    (d e : K) : 0 ≤ D.rate t w n z d e := by
  have q : (len w (D.insideSet t z d)+len w (D.insideSet t z e))/2 ≤ len w (D.ask t) := by
    linarith only [len_le wn (D.inside_sub t z d),len_le wn (D.inside_sub t z e)]
  have l := mul_le_mul_of_nonneg_left q (div_nonneg b.aG_nn a.le)
  rw [div_mul_cancel₀ _ a.ne'] at l
  exact div_nonneg (sub_nonneg.mpr (l.trans b.aG_le)) (by norm_num)

omit [Fintype K] in
theorem rate_le (wn : 0 ≤ w) (b : Basic n) (D : Tape K) (t : ℕ) (z : Multiset K)
    (d e : K) : D.rate t w n z d e ≤ n.G0/2 := by
  exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg
    (div_nonneg b.aG_nn (len_nn wn _))
    (div_nonneg (add_nonneg (len_nn wn _) (len_nn wn _)) (by norm_num)))) (by norm_num)

#print axioms Catalog.rate_eq
#print axioms rate_nn

end
end Aloha.Tape
