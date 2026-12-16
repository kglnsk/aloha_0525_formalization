import RealSlot

/-! A null query cannot remove a positive mass from any support.
Every label in a live cloud misses the query. -/
namespace Aloha.Geometry
open Poisson Finset
open scoped Classical
noncomputable section

variable {K : Type} {S : Finset K} {w : K → ℝ}

theorem diff_null (wn : 0 ≤ w) (a : len w S = 0) (R : Finset K) :
    len w (R \ S) = len w R := by
  have b := le_antisymm ((len_le wn (inter_subset_right (s₁:=R))).trans_eq a)
    (len_nn wn _)
  exact (by simpa only [b,add_zero] using (len_parts w R S).symm)

theorem Box.price_null (wn : 0 ≤ w) (a : len w S = 0) (Q : Box K) :
    (Q.outside S).price w = Q.price w := by
  simp only [price,outside,diff_null wn a]

theorem count_null {x : Multiset K} (wn : 0 ≤ w) (a : len w S = 0) (l : lives w x) :
    Poisson.count S x = 0 := by
  rw [Poisson.count,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  exact fun k m i => (len_pos_of wn i (l k m)).ne' a

end
end Aloha.Geometry

namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


theorem null_debit (c : D.Clean (t+1)) (wn : 0 ≤ w) (a : D.length t w = 0)
    (m : D.Matches t x) (q : Poisson.count (D.ask t) x = 0) : D.debit t w x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [D.loss_orders]
  refine Eq.trans ?_ (pairs_nil x)
  apply pairs_congr
  rintro k l y rfl
  by_cases f : D.active t i k l y
  · have b := no_hit q (Multiset.mem_cons_self _ _)
    have g := no_hit q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have r := f.rectangles m
    have e : Poisson.count (D.ask t) y = 0 := by
      rwa [count_one,count_one,if_neg b,if_neg g,add_zero,add_zero] at q
    rw [if_pos f,D.loss_formula c,Box.decrease,e,byCount,if_pos rfl,
      Box.at_pair _ _ _ r.1 r.2]
    simp only [b,g,not_false_eq_true,and_self,if_true,false_and,if_false,and_false,
      Box.price_null (part_nn wn _) a,sub_self]
  exact if_neg f

theorem null_solo (wn : 0 ≤ w) (a : len w (D.ask t) = 0)
    (q : Poisson.count (D.ask t) x = 0) : D.soloDebit t w x = 0 := by
  apply sum_eq_zero
  intro i _
  refine Eq.trans ?_ (pairs_nil x)
  apply pairs_congr
  rintro k l y rfl
  have g := no_hit q (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  simp [soloLoss,g,diff_null wn a]

#print axioms null_debit
#print axioms null_solo

end
end Aloha.Tape
