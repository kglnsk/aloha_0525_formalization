import Refresh
import PublicTree

/-! Transfer a one-cell inequality simultaneously over all disjoint
success cells. Taking 'ordered' false allows arbitrary statistics and
gives equality on applying the same lemma to the negative statistic. -/
namespace Aloha.Poisson
open Discrete Finset
open scoped Classical
noncomputable section

structure Family (K J L : Type) [Fintype K] [Fintype L] (ordered : Prop) where
  S : J → Finset K
  w : J → K → ℝ
  p : J → L → ℝ
  m : J → L → Multiset K
  H : J → ℝ
  ker : J → ℕ → ℝ
  disj : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  support : ∀ i k, w i k ≠ 0 → k ∈ S i
  wn : ∀ i, 0 ≤ w i
  pn : ∀ i l, 0 ≤ p i l
  total : ∀ i, ∑ l, p i l = 1
  hn : ∀ i, 0 ≤ H i
  kn : ∀ i n, 0 ≤ ker i n
  kb : ∀ i, Bdd (ker i)
  cell : ∀ j (f : Multiset K → ℝ), Bdd f → (ordered → Rising f) →
    H j*(∑ l, p j l*f (m j l)) ≤ U (w j) (fun x => ker j x.card*f x)

namespace Family
variable {K J L : Type} [Fintype K] [Fintype L] {ordered : Prop}
    (P : Family K J L ordered) {s : Finset J} {j : J} {f : Multiset K → ℝ}

def product (s : Finset J) (x : Multiset K) :=
  ∏ i ∈ s, P.ker i (count (P.S i) x)
def after (j : J) (f : Multiset K → ℝ) (x : Multiset K) :=
  ∑ l, P.p j l*f (x+P.m j l)

theorem product_bdd (s : Finset J) : Bdd (P.product s) :=
  Reference.Word.prod_bdd (fun i => (P.kb i).comp (count (P.S i)))
theorem product_nn (s : Finset J) (x : Multiset K) : 0 ≤ P.product s x :=
  prod_nonneg fun i _ => P.kn i _
theorem total_nn (s : Finset J) : 0 ≤ ∑ i ∈ s, P.w i :=
  sum_nonneg fun i _ => P.wn i
theorem after_bdd (j : J) (b : Bdd f) : Bdd (P.after j f) := by
  obtain ⟨B,h,p⟩ := b
  refine ⟨B,h,fun x => ?_⟩
  apply le_trans (abs_sum_le_sum_abs _ _)
  have e : (∑ l, P.p j l*B) = B := by rw [← sum_mul,P.total,one_mul]
  apply le_trans _ e.le
  exact sum_le_sum fun l _ => by
    rw [abs_mul,abs_of_nonneg (P.pn j l)]
    exact mul_le_mul_of_nonneg_left (p _) (P.pn j l)

theorem after_up (j : J) (b : Rising f) : Rising (P.after j f) := by
  intro x y
  refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (P.pn j l)
  rw [add_right_comm]
  exact b _ _

theorem elsewhere (hj : j ∉ s) {x : Multiset K} (h : lives (∑ i ∈ s, P.w i) x) :
    count (P.S j) x = 0 := by
  rw [count, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro k hk q
  apply h k hk
  rw [Finset.sum_apply]
  refine sum_eq_zero fun i hi => ?_
  by_contra v
  exact disjoint_left.mp (P.disj j i (fun r => hj (r.symm ▸ hi))) q (P.support i k v)

theorem multiply (hj : j ∉ s) (x y : Multiset K) (h : lives (∑ i ∈ s, P.w i) x)
    (b : lives (P.w j) y) :
    P.product (insert j s) (x+y) = P.product s x * P.ker j y.card := by
  have t : Within (P.S j) y := fun k hk => P.support j k (b k hk)
  rw [product,prod_insert hj,count_add,P.elsewhere hj h,zero_add,count_self t,mul_comm]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [count_add,count_disjoint t (P.disj j i (fun r => hj (r.symm ▸ hi))),add_zero]

theorem add_cell (hj : j ∉ s) (b : Bdd f) (r : ordered → Rising f) :
    P.H j*U (∑ i ∈ s, P.w i) (fun x => P.product s x*P.after j f x) ≤
      U (∑ i ∈ insert j s, P.w i) (fun x => P.product (insert j s) x*f x) := by
  have q := (P.product_bdd (insert j s)).mul b
  rw [sum_insert hj,add_comm,Poisson.split (P.total_nn s) (P.wn j) q,← U_mul]
  apply U_mono (P.total_nn s) ((bdd_const _).mul ((P.product_bdd s).mul (P.after_bdd j b)))
    (bdd_split (P.wn j) q)
  intro x h
  have rb : ordered → Rising (fun y => f (x+y)) := by
    intro o y z
    dsimp only
    rw [← add_assoc]
    exact r o _ _
  have g := P.cell j _ (b.comp (fun y => x+y)) rb
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left g (P.product_nn s x))
  rw [← U_mul]
  apply le_of_eq (U_congr (P.wn j) _)
  intro y n
  rw [P.multiply hj x y h n,mul_assoc]

variable [Fintype J]

theorem many (s : Finset J) (b : Bdd f) (r : ordered → Rising f) :
    (∏ i ∈ s, P.H i)*ensemble P.p P.m s f ≤
      U (∑ i ∈ s, P.w i) (fun x => P.product s x*f x) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [ensemble,product,← sum_mul,joint_sum,P.total]
  | @insert j s hj ih =>
    rw [prod_insert hj,mul_assoc,enlarge _ _ _ hj (P.total j)]
    exact (mul_le_mul_of_nonneg_left (ih (P.after_bdd j b) (fun o => P.after_up j (r o)))
      (P.hn j)).trans (P.add_cell hj b r)

#print axioms many
end Family
end
end Aloha.Poisson
