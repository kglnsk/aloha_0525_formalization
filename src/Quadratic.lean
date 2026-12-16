import WitnessGraph
/-!
Quadratic bound on the incident edge sum. The right-hand side uses all ordered nonedges
from distinct origins, hence factor 1/4. The left-hand side is written
with the actual directed incidence sum, including the 2/3 discount.
-/
namespace Aloha.Graph
open Classical Finset
noncomputable section
variable {V W O : Type} [Fintype V] [Fintype W]

def directed (F : W → Finset V) (cost : V → ℝ) :=
  ∑ i, ∑ x ∈ F i, ∑ _y ∈ (F i).erase x, cost x / ratio F i x

theorem directed_eq (F : W → Finset V) (cost : V → ℝ) :
    directed F cost = ∑ x, degree F x * cost x := by
  simp only [directed,degree,sum_mul]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset W))]
  apply sum_congr rfl
  intro i _
  rw [← sum_subset (f := fun x => localDegree F i x * cost x) (subset_univ (F i))
    (by intro x _ h; simp [localDegree,h])]
  apply sum_congr rfl
  intro x hx
  have pos := card_pos.mpr (show (F i).Nonempty from ⟨x,hx⟩)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,Nat.cast_sub (by omega),localDegree,if_pos hx]
  push_cast
  ring

def Other (F : W → Finset V) (org : V → O) (x y : V) :=
  org x ≠ org y ∧ ¬ Adj F x y

def cross (F : W → Finset V) (org : V → O) (K : V → V → ℝ) :=
  ∑ x, ∑ y, if Other F org x y then K x y else 0

def cluster (org : V → O) (x : V) := univ.filter (fun y => org x = org y)

theorem inside (org : V → O) (j b : V → ℝ)
    (bound : ∀ x, ((cluster org x).card:ℝ) ≤ j x) :
    (∑ x, ∑ y, if org x = org y then b x*b y else 0) ≤ ∑ x, j x*b x^2 := by
  let f := fun x y => if org x = org y then b x^2 else 0
  have l : ∀ x y, 2 * (if org x = org y then b x*b y else 0) ≤ f x y + f y x := by
    intro x y
    by_cases h : org x = org y
    · simp only [f,h,if_true]
      linarith [sq_nonneg (b x - b y)]
    · simp [f,h,Ne.symm h]
  have sum := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => l x y))
  have sym : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  simp only [← mul_sum,sum_add_distrib,sym] at sum
  have localBound : ∀ x, (∑ y, f x y) ≤ j x*b x^2 := by
    intro x
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bound x) (sq_nonneg _)
  linarith [sum_le_sum (s := univ) (fun x _ => localBound x)]

variable {F : W → Finset V}

theorem splitSquare (size : Sizes F) (org : V → O) (j b : V → ℝ)
    (bound : ∀ x, ((cluster org x).card:ℝ) ≤ j x) (nn : ∀ x, 0 ≤ b x) :
    (∑ x, b x)^2 ≤ (∑ x, (j x + degree F x)*b x^2) + cross F org (fun x y => b x*b y) := by
  have pair : ∀ x y, b x*b y ≤ (if org x = org y then b x*b y else 0) +
      (if Adj F x y then b x*b y else 0) + (if Other F org x y then b x*b y else 0) := by
    intro x y
    have := mul_nonneg (nn x) (nn y)
    unfold Other
    split_ifs <;> first | linarith | grind
  have sum := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => pair x y))
  simp only [sum_add_distrib] at sum
  rw [sq,sum_mul_sum]
  simp only [add_mul,sum_add_distrib]
  exact sum.trans (add_le_add_left (add_le_add (inside org j b bound) (edgeSharing size b nn)) _)

theorem squareStep {B Q g : ℝ} (q : 0 ≤ Q) (g0 : 0 ≤ g) (h : B^2 ≤ 4*g*Q) :
    B ≤ g + Q := by
  by_contra n
  have l : 0 ≤ g+Q := by linarith
  have p := mul_pos (show 0 < B-(g+Q) by linarith) (show 0 < B+(g+Q) by linarith)
  linarith [sq_nonneg (g-Q)]

theorem quadratic (size : Sizes F) (org : V → O) (j s P A G L cost : V → ℝ) (g : ℝ)
    (g0 : 0 ≤ g) (sn : ∀ x, 0 ≤ s x) (pn : ∀ x, 0 ≤ P x)
    (an : ∀ x, 0 ≤ A x) (gn : ∀ x, 0 ≤ G x)
    (bound : ∀ x, ((cluster org x).card:ℝ) ≤ j x)
    (mat : ∀ x, (j x + degree F x)*P x^2 ≤ 2*g*A x)
    (base : ∀ x, P x^2 ≤ g*G x)
    (localBound : ∀ x, L x - 2*degree F x*cost x ≤ 2*P x*s x - A x*s x^2) :
    (∑ x, L x/2) - directed F cost ≤
      g + cross F org (fun x y => (G x+G y)/2*s x*s y) / 4 := by
  let b := fun x => P x * s x
  let D := ∑ x, A x * s x^2
  let C := cross F org (fun x y => (G x+G y)/2*s x*s y)
  have bd := splitSquare size org j b bound (fun x => mul_nonneg (pn x) (sn x))
  have diag : (∑ x, (j x + degree F x)*b x^2) ≤ 2*g*D := by
    unfold D
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    unfold b
    linarith [mul_le_mul_of_nonneg_right (mat x) (sq_nonneg (s x))]
  have off : cross F org (fun x y => b x*b y) ≤ g*C := by
    unfold C cross
    simp only [mul_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    split
    · have l : P x * P y ≤ g * ((G x+G y)/2) := by
        linarith [sq_nonneg (P x-P y),base x,base y]
      unfold b
      linarith [mul_le_mul_of_nonneg_right l (mul_nonneg (sn x) (sn y))]
    · simp
  have dn : 0 ≤ D := sum_nonneg (fun x _ => mul_nonneg (an x) (sq_nonneg _))
  have cn : 0 ≤ C := by
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (mul_nonneg (div_nonneg (add_nonneg (gn x) (gn y)) (by norm_num))
        (sn x)) (sn y)
    · exact le_rfl
  have result := squareStep (B := ∑ x, b x) (Q := D/2+C/4) (by positivity) g0 (by linarith)
  have l : ∀ x, L x/2 - degree F x*cost x ≤ b x - (A x*s x^2)/2 := by
    intro x
    unfold b
    linarith [localBound x]
  have summed := sum_le_sum (s := univ) fun x _ => l x
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul] at summed
  rw [directed_eq]
  change _ ≤ g+C/4
  unfold D at result
  simp only [div_eq_mul_inv,← sum_mul]
  linarith

#print axioms directed_eq
#print axioms quadratic
end
end Aloha.Graph
