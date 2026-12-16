import HitIntegral

/-! The three possible expenses in the one-group case may vary with
the position k of the first participant. Average over its partners
before applying any scalar bound. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h d r : ℝ} {n : Profile}
  {f : Multiset K → ℝ} {E : Finset K}

omit [Fintype K] in
theorem sum_compare (wn : 0 ≤ w) {g l : K → ℝ} (q : ∀ k ∈ E, w k ≠ 0 → g k ≤ l k) :
    ∑ k ∈ E, w k*g k ≤ ∑ k ∈ E, w k*l k := by
  refine sum_le_sum fun k hk => ?_
  by_cases z : w k = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (q k hk z) (wn k)

omit [Fintype K] in
theorem sum_cap (wn : 0 ≤ w) {g : K → ℝ} (q : ∀ k ∈ E, w k ≠ 0 → g k ≤ r) :
    ∑ k ∈ E, w k*g k ≤ len w E*r := by
  rw [len,sum_mul]
  exact sum_compare wn q

theorem len_compl (w : K → ℝ) (E : Finset K) : len w Eᶜ = size w - len w E :=
  len_diff w (subset_univ _)

omit [Fintype K] in
def PairLimit (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) (h d : ℝ) :=
  ∀ k ∈ E, w k ≠ 0 → ∀ j ∈ E, w j ≠ 0 → f (k ::ₘ {j})+h+beta ≤ d

theorem hit_bound (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (p : Prices a h n) (bf : Bdd f) (t : HitTail w E f a h)
    (s : ∀ k ∈ E, w k ≠ 0 → offset w E f a b h n k ≤ r) (u : PairLimit w E f h d) :
    U w (hit E f) - birth b/2 ≤ b*(I0 a b h n+r)+b*b*d/2 := by
  have v := sum_cap wn s
  rw [l] at v
  have m : withinPairs w E f h ≤ b*b*d/2 := by
    rw [← l,← area_const]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_compare wn fun k hk p => sum_compare wn (u k hk p)
  linarith only [v,m,hit_integral wn ap eq l p bf t]

def PairLine (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) (h : ℝ)
    (k : K) (u v : ℝ) : Prop :=
  f {k} ≤ u ∧ ∀ j ∉ E, w j ≠ 0 → f (k ::ₘ {j})+h ≤ v

theorem offset_line (wn : 0 ≤ w) (eq : size w = a) (l : len w E = b)
    {k : K} {u v : ℝ} (q : PairLine w E f h k (singleBase a b h n + u) v) :
    offset w E f a b h n k ≤ u+(a-b)*v := by
  apply add_le_add (by linarith [q.1])
  have e := (len_compl w E).trans (congrArg₂ (·-·) eq l)
  rw [← e]
  exact sum_cap wn fun j hj => q.2 j (mem_compl.mp hj)

def OneLine (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ)
    (a b h : ℝ) (n : Profile) (k : K) :=
  PairLine w E f h k (singleBase a b h n + (n.gs + hit0 a n b)) (n.d1+eta) ∨
  PairLine w E f h k (singleBase a b h n + Shape.survivorRate b) (Price.solo+eta) ∨
  PairLine w E f h k (singleBase a b h n + n.gs) (Scalar.Pi b+eta)

theorem one_group (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (p : Prices a h n) (m : Mixed a b h n) (bf : Bdd f) (t : HitTail w E f a h)
    (s : ∀ k ∈ E, w k ≠ 0 → OneLine w E f a b h n k) (u : PairLimit w E f h 0) :
    U w (hit E f) - birth b/2 ≤ 0 := by
  have z : ∀ k ∈ E, w k ≠ 0 → offset w E f a b h n k ≤ -I0 a b h n := by
    intro k hk g
    rcases s k hk g with x|x|x
    · exact (offset_line wn eq l x).trans (by linarith only [m.hit])
    · exact (offset_line wn eq l x).trans (by linarith only [m.solo])
    · exact (offset_line wn eq l x).trans (by linarith only [m.deposit])
  simpa using hit_bound wn ap eq l p bf t z u

theorem past_group (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (p : Prices a h n) (m : Mixed a b h n) (bf : Bdd f) (t : HitTail w E f a h)
    (s : ∀ k ∈ E, w k ≠ 0 → PairLine w E f h k (singleBase a b h n + (psi-eta)) (Ypast a n))
    (u : PairLimit w E f h (-beta-d)) :
    U w (hit E f) - birth b/2 ≤ -(b*b*d/2) := by
  have z := hit_bound wn ap eq l p bf t (fun k hk g => offset_line wn eq l (s k hk g)) u
  linarith only [z,mul_nonpos_of_nonneg_of_nonpos ((len_nn wn E).trans l.le) m.past]

#print axioms one_group
#print axioms past_group
end
end Aloha.Poisson
