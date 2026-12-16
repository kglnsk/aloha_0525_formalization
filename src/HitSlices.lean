import LevelCosts

/-! Exact singleton and pair integrals on configurations meeting E.
A mixed unordered pair is counted once. A pair within E is counted
with factor 1/2 on the ordered product. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

def hit (E : Finset K) (f : Multiset K → ℝ) (x : Multiset K) := ind (meets E) x*f x

omit [Fintype K] in
theorem hit_bdd (E : Finset K) (b : Bdd f) : Bdd (hit E f) :=
  (Bdd.indicator _).mul b

theorem hit_one (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) :
    vol w 1 (hit E f) = ∑ k ∈ E, w k*f {k} := by
  rw [one]
  simp [hit,ind,meets,ite_mul,mul_ite]

omit [Fintype K] in
theorem area_swap (w : K → ℝ) (R S : Finset K) (g : K → K → ℝ) :
    area w R S g = area w S R (fun j k => g k j) := by
  simp only [area,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem hit_two (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) :
    vol w 2 (hit E f) =
      area w E Eᶜ (fun k j => f (k ::ₘ {j})) + area w E E (fun k j => f (k ::ₘ {j}))/2 := by
  let g := fun k j : K => f (k ::ₘ {j})
  have s : area w Eᶜ E g = area w E Eᶜ g := by
    rw [area_swap]
    exact area_eq fun _ _ _ _ => congrArg f (Multiset.cons_swap _ _ 0)
  have e : (fun k j => hit E f (k ::ₘ {j})) =
      fun k j => onRect E Eᶜ g k j + onRect Eᶜ E g k j + onRect E E g k j := by
    funext k j
    by_cases p : k ∈ E <;> by_cases q : j ∈ E <;> simp [onRect,p,q,g,hit,ind,meets]
  rw [two]
  change area w univ univ (fun k j => hit E f (k ::ₘ {j}))/2 =
    area w E Eᶜ g + area w E E g/2
  rw [e,area_add,area_add,area_inter,area_inter,area_inter]
  simp only [univ_inter,s]
  ring

theorem geometric_cancel (ap : 0 < a) (b : ℝ) (k : ℕ) :
    b*a^(k+1)*geometric ((a-b)/a) (k+2) = a^(k+2)-(a-b)^(k+2) := by
  let v := (a-b)/a
  have t : a*(1-v) = b := by unfold v; field_simp; ring
  have j : a*v = a-b := by unfold v; field_simp
  have g : geometric v (k+2) * (1-v) = 1-v^(k+2) := by
    unfold geometric
    rw [← neg_sub v 1,mul_neg,geom_sum_mul,neg_sub]
  calc
    _ = a^(k+2)*(geometric v (k+2)*(1-v)) := by
      conv_lhs => lhs; lhs; rw [← t]
      change _ * geometric v _ = _
      ring
    _ = _ := by rw [g,mul_sub,mul_one,← mul_pow,j]

theorem hit_essential (ap : 0 < a) (b h : ℝ) (k : ℕ) :
    b*essentialTerm a h ((a-b)/a) k =
      hn a h (k+2)*(coeff a (k+2)-coeff (a-b) (k+2)) := by
  unfold essentialTerm coeff
  rw [← sub_div,← geometric_cancel ap b k]
  ring

theorem share (b : ℝ) : b*birthShare b = birth b/2 := by
  by_cases z : b = 0
  · simp [z,birth,min_eq_left Shape.cp.le]
  unfold birthShare
  field_simp

#print axioms hit_two
end
end Aloha.Poisson
