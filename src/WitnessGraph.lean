import Rates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
Sharing an edge product. Witnesses are indexed so that even several
different triples with the same two graph vertices can occur. All sums
over pairs below are ordered.
-/
namespace Aloha.Graph
open Classical Finset
noncomputable section
variable {V W : Type} (F : W → Finset V)

def Sizes := ∀ i, (F i).card = 2 ∨ (F i).card = 3
def Adj (x y : V) := x ≠ y ∧ ∃ i, x ∈ F i ∧ y ∈ F i
def Another (i : W) (x y : V) := ∃ j, j ≠ i ∧ x ∈ F j ∧ y ∈ F j
def ratio (i : W) (x : V) : ℝ :=
  if (F i).card = 3 ∧ ∃ j, j ≠ i ∧ (F i).erase x ⊆ F j then 3/2 else 1
def part (i : W) (x y : V) : ℝ :=
  if x ∈ F i ∧ y ∈ F i ∧ x ≠ y then
    if (F i).card = 3 ∧ Another F i x y then 1/2 else 1
  else 0
def localDegree (i : W) (x : V) : ℝ :=
  if x ∈ F i then ((F i).card-1 : ℝ) / ratio F i x else 0
def degree [Fintype W] (x : V) := ∑ i, localDegree F i x

variable {F} {x y z : V} {i : W}

theorem ratio_le (F : W → Finset V) (i : W) (x : V) :
    1 ≤ ratio F i x ∧ ratio F i x ≤ 3/2 := by
  unfold ratio
  split <;> norm_num

theorem ratio_pos (F : W → Finset V) (i : W) (x : V) : 0 < ratio F i x :=
  lt_of_lt_of_le zero_lt_one (ratio_le F i x).1

theorem part_symm (F : W → Finset V) (i : W) (x y : V) :
    part F i x y = part F i y x := by
  have a : Another F i x y ↔ Another F i y x := by
    unfold Another
    constructor <;> rintro ⟨j,l,m,n⟩ <;> exact ⟨j,l,n,m⟩
  have b : (x ∈ F i ∧ y ∈ F i ∧ x ≠ y) ↔ (y ∈ F i ∧ x ∈ F i ∧ y ≠ x) := by grind
  unfold part
  simp only [a,b]

theorem part_nonneg (F : W → Finset V) (i : W) (x y : V) :
    0 ≤ part F i x y := by unfold part; split_ifs <;> norm_num

theorem part_half (m : x ∈ F i) (n : y ∈ F i) (ne : x ≠ y) :
    1/2 ≤ part F i x y := by
  rw [part,if_pos ⟨m,n,ne⟩]
  split <;> norm_num

theorem cover [Fintype W] (h : Adj F x y) : 1 ≤ ∑ i, part F i x y := by
  obtain ⟨ne,i,hx,hy⟩ := h
  by_cases a : Another F i x y
  · obtain ⟨j,ji,jx,jy⟩ := a
    have le := sum_le_sum_of_subset_of_nonneg (f := fun k => part F k x y)
      (subset_univ ({j,i} : Finset W)) (fun k _ _ => part_nonneg F k x y)
    rw [sum_pair ji] at le
    linarith [part_half hx hy ne,part_half jx jy ne]
  · have one : part F i x y = 1 := by simp [part,hx,hy,ne,a]
    exact one.ge.trans (single_le_sum (f := fun k => part F k x y)
      (fun k _ => part_nonneg F k x y) (mem_univ i))

theorem opposite (m : x ∈ F i) (n : y ∈ F i) (xy : x ≠ y)
    (card : (F i).card = 3) (opp : (F i).erase z = {x,y}) :
    part F i x y = 2 - ratio F i z := by
  have exists_iff : (∃ j, j ≠ i ∧ (F i).erase z ⊆ F j) ↔ Another F i x y := by
    rw [opp]
    unfold Another
    constructor
    · rintro ⟨j,l,s⟩
      exact ⟨j,l,s (by simp),s (by simp)⟩
    · rintro ⟨j,l,m,n⟩
      refine ⟨j,l,?_⟩
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      grind
  rw [part,if_pos ⟨m,n,xy⟩,ratio]
  simp only [card,true_and,exists_iff]
  split <;> norm_num

theorem row [Fintype V] (size : Sizes F) (i : W) (x : V) :
    ∑ y, part F i x y * ratio F i y ≤
        (if x ∈ F i then ((F i).card-1 : ℝ) else 0) := by
  by_cases hx : x ∈ F i
  · rw [if_pos hx]
    have sub : ∑ y, part F i x y * ratio F i y =
        ∑ y ∈ (F i).erase x, part F i x y * ratio F i y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ h
      rw [mem_erase] at h
      have n : ¬(x ∈ F i ∧ y ∈ F i ∧ x ≠ y) := by grind
      simp [part,n]
    rw [sub]
    have c := card_erase_of_mem hx
    rcases size i with two|three
    · obtain ⟨y,e⟩ := card_eq_one.mp (by omega : ((F i).erase x).card = 1)
      have m : y ∈ (F i).erase x := by rw [e]; simp
      obtain ⟨yx,hy⟩ := mem_erase.mp m
      rw [e,sum_singleton]
      norm_num [part,ratio,hx,hy,yx.symm,two]
    · obtain ⟨y,z,yz,e⟩ := card_eq_two.mp (by omega : ((F i).erase x).card = 2)
      have m : y ∈ (F i).erase x := by rw [e]; simp
      have n : z ∈ (F i).erase x := by rw [e]; simp
      obtain ⟨yx,hy⟩ := mem_erase.mp m
      obtain ⟨zx,hz⟩ := mem_erase.mp n
      have eq : F i = {x,y,z} := by rw [← e,insert_erase hx]
      have ez : (F i).erase z = {x,y} := by
        ext u
        rw [eq]
        simp only [mem_erase,mem_insert,mem_singleton]
        grind
      have ey : (F i).erase y = {x,z} := by
        ext u
        rw [eq]
        simp only [mem_erase,mem_insert,mem_singleton]
        grind
      rw [e,sum_pair yz,opposite hx hy yx.symm three ez,opposite hx hz zx.symm three ey,three]
      have a := mul_nonneg (sub_nonneg.mpr (ratio_le F i y).1)
        (sub_nonneg.mpr (ratio_le F i z).1)
      norm_num
      linarith
  · simp [part,hx]

theorem weightedRow [Fintype V] (size : Sizes F) (i : W) (x : V) (b : V → ℝ) :
    ∑ y, part F i x y * (ratio F i y / ratio F i x) * b x ^ 2 ≤
      localDegree F i x * b x ^ 2 := by
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp_rw [← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  have h := div_le_div_of_nonneg_right (row size i x) (ratio_pos F i x).le
  unfold localDegree
  split_ifs at * <;> simpa using h

theorem weightedPair (F : W → Finset V) (i : W) (x y : V) (b : V → ℝ) :
    2 * (part F i x y * (b x * b y)) ≤
      part F i x y * (ratio F i y / ratio F i x) * b x^2 +
      part F i y x * (ratio F i x / ratio F i y) * b y^2 := by
  have u := ratio_pos F i x
  have v := ratio_pos F i y
  have h : 2*(b x*b y) ≤ (ratio F i y / ratio F i x)*b x^2 +
                          (ratio F i x / ratio F i y)*b y^2 := by
    field_simp
    linarith [sq_nonneg (ratio F i y*b x - ratio F i x*b y)]
  rw [part_symm F i y x]
  linarith [mul_le_mul_of_nonneg_left h (part_nonneg F i x y)]

theorem oneWitness [Fintype V] (size : Sizes F) (i : W) (b : V → ℝ) :
    ∑ x, ∑ y, part F i x y * (b x * b y) ≤ ∑ x, localDegree F i x * b x ^ 2 := by
  let f := fun x y => part F i x y * (ratio F i y / ratio F i x) * b x ^ 2
  have a : (∑ x, ∑ y, 2 * (part F i x y * (b x * b y))) ≤
      ∑ x, ∑ y, (f x y + f y x) :=
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => weightedPair F i x y b))
  have sym : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  simp only [← mul_sum,sum_add_distrib,sym] at a
  exact (show (∑ x, ∑ y, part F i x y * (b x*b y)) ≤ ∑ x, ∑ y, f x y by
    linarith).trans (sum_le_sum (fun x _ => weightedRow size i x b))

theorem edgeSharing [Fintype V] [Fintype W] (size : Sizes F)
    (b : V → ℝ) (nn : ∀ x, 0 ≤ b x) :
    (∑ x, ∑ y, if Adj F x y then b x*b y else 0) ≤ ∑ x, degree F x * b x ^ 2 := by
  have coverXY : ∀ x y, (if Adj F x y then b x*b y else 0) ≤
      ∑ i, part F i x y * (b x*b y) := by
    intro x y
    have p := mul_nonneg (nn x) (nn y)
    split
    · rename_i h
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right (cover h) p
    · exact sum_nonneg (fun i _ => mul_nonneg (part_nonneg F i x y) p)
  calc
    _ ≤ ∑ x, ∑ y, ∑ i, part F i x y * (b x*b y) :=
      sum_le_sum (fun x _ => sum_le_sum fun y _ => coverXY x y)
    _ = ∑ i, ∑ x, ∑ y, part F i x y * (b x*b y) := by
      rw [sum_comm (s := (univ : Finset W)) (t := (univ : Finset V))]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ i, ∑ x, localDegree F i x * b x^2 := sum_le_sum fun i _ => oneWitness size i b
    _ = _ := by simp only [degree,sum_mul]; exact sum_comm

def Grid (m : ℝ) := m = 0 ∨ ∃ k : ℕ, 3 ≤ k ∧ m = (k:ℝ)/3

theorem degreeGrid [Fintype W] (size : Sizes F) (x : V) : Grid (degree F x) := by
  have each : ∀ i, Grid (localDegree F i x) := by
    intro i
    unfold localDegree
    split
    · rcases size i with h|h
      · exact .inr ⟨3,le_rfl,by norm_num [ratio,h]⟩
      · unfold ratio
        split
        · exact .inr ⟨4,by decide,by norm_num [h]⟩
        · exact .inr ⟨6,by decide,by norm_num [h]⟩
    · exact .inl rfl
  unfold degree
  suffices ∀ S : Finset W, Grid (∑ i ∈ S, localDegree F i x) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact .inl (by simp)
  | @insert i T hi ih =>
    rw [sum_insert hi]
    rcases each i with e|⟨k,hk,eq⟩
    · rwa [e,zero_add]
    rcases ih with e|⟨j,hj,h⟩
    · rw [e,add_zero]; exact .inr ⟨k,hk,eq⟩
    · exact .inr ⟨k+j,by omega,by rw [eq,h,Nat.cast_add]; ring⟩

#print axioms edgeSharing
#print axioms degreeGrid
end
end Aloha.Graph
