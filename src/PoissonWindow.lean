import ReferenceCell

/-! Freezing the exterior of a query. An earlier clearance disjoint
from it has a fixed count. Old collision conditions stay increasing
as points are added in the query. -/
namespace Aloha.Poisson
open Reference Finset Price
open scoped Classical
noncomputable section

variable {K : Type}

def part (w : K → ℝ) (S : Finset K) (k : K) := if k ∈ S then w k else 0
def count (S : Finset K) (x : Multiset K) := (x.filter (· ∈ S)).card
def rate (w : K → ℝ) (k : K) := lam*w k
def Within (S : Finset K) (x : Multiset K) := ∀ k ∈ x, k ∈ S

variable {x y : Multiset K} {w : K → ℝ} {S T : Finset K}

theorem part_nn (wn : 0 ≤ w) (S : Finset K) : 0 ≤ part w S := by
  intro k
  unfold part
  split
  · exact wn k
  exact le_rfl

theorem rate_nn (wn : 0 ≤ w) : 0 ≤ rate w :=
  fun k => mul_nonneg Normal.lam_pos.le (wn k)

theorem part_rate (w : K → ℝ) (S : Finset K) : part (rate w) S = rate (part w S) := by
  ext k
  by_cases h : k ∈ S <;> simp [part,rate,h]

theorem cut (w : K → ℝ) (S : Finset K) :
    outside w (· ∈ S) + part w S = w := by
  ext k
  by_cases h : k ∈ S <;> simp [part,outside,h]

theorem part_mem (h : lives (part w S) x) : Within S x := by
  intro k hk
  by_contra v
  exact h k hk (if_neg v)

theorem Within.add (a : Within S x) (b : Within S y) : Within S (x+y) :=
  fun k hk => (Multiset.mem_add.mp hk).elim (a k) (b k)

@[simp] theorem count_zero (S : Finset K) : count S 0 = 0 := by simp [count]
theorem count_add (S : Finset K) (x y : Multiset K) :
    count S (x+y) = count S x+count S y := by
  simp [count, Multiset.filter_add]

theorem count_self (p : Within S x) : count S x = x.card :=
  congrArg Multiset.card (Multiset.filter_eq_self.mpr p)
theorem count_disjoint (p : Within S x) (q : Disjoint S T) : count T x = 0 := by
  rw [count,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  exact fun k hk => disjoint_left.mp q (p k hk)

theorem count_out (h : lives (outside w (· ∈ S)) x) : count S x = 0 := by
  rw [count,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  exact fun k hk m => h k hk (if_pos m)

theorem outside_nn (wn : 0 ≤ w) (P : K → Prop) : 0 ≤ outside w P := by
  intro k
  unfold outside
  split
  · exact le_rfl
  · exact wn k

variable [Fintype K]

theorem rate_size (w : K → ℝ) : size (rate w) = lam*size w := by
  simp [rate,size,mul_sum]
theorem part_size (w : K → ℝ) (S : Finset K) : size (part w S) = ∑ k ∈ S, w k := by
  simp [size,part]

theorem slice (wn : 0 ≤ w) (S : Finset K) {f : Multiset K → ℝ} (b : Bdd f) :
    U w f = U (outside w (· ∈ S)) (fun x => U (part w S) (fun y => f (x+y))) :=
  (congrArg (fun r => U r f) (cut w S).symm).trans
    (Poisson.split (outside_nn wn _) (part_nn wn _) b)

theorem conditional (wn : 0 ≤ w) (S : Finset K) {u v : ℝ} {f : Multiset K → ℝ}
    (b : Bdd f) (p : ∀ x, 0 ≤ f x)
    (fixed : ∀ x y, Within S y → f (x+y) = f x)
    {E : Multiset K → Prop} (up : Up E)
    (nul : size (part w S) = 0 → u = 0 ∧ v = 0) :
    U (rate w) (fun x => (f x * ind E x)*total (size (part w S)) u v (count S x)) ≤
      U (rate w) (fun x => f x * ind E x) := by
  let a := size (part w S)
  let r := part (rate w) S
  have rn := rate_nn wn
  have b1 := b.mul (Bdd.indicator E)
  have b2 := b1.mul (bdd_total a u v (count S))
  rw [slice rn S b2,slice rn S b1]
  apply U_mono (outside_nn rn _) (bdd_split (part_nn rn S) b2) (bdd_split (part_nn rn S) b1)
  intro x hx
  let Q := fun y => E (x+y)
  have q : Up Q := by intro y z h; simpa [Q,add_assoc] using up _ z h
  have ar : size r = lam*a := by rw [show r = rate (part w S) from part_rate _ _,rate_size]
  have z := cell (part_nn rn S) ar q (size_nn (part_nn wn S)) nul
  have m := mul_le_mul_of_nonneg_left z (p x)
  rw [← U_mul,← U_mul] at m
  apply le_trans _ (m.trans _)
  · apply le_of_eq (U_congr (part_nn rn S) _)
    intro y hy
    rw [fixed x y (part_mem hy), count_add,count_out hx,count_self (part_mem hy),zero_add]
    have h : ind E (x+y) = ind Q y := rfl
    rw [h]; ring
  · apply le_of_eq (U_congr (part_nn rn S) _)
    intro y hy
    rw [fixed x y (part_mem hy)]
    rfl

#print axioms conditional
end
end Aloha.Poisson
