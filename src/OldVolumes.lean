import FreeWindow

/-! Volumes V(i,j) for a pair of disjoint regions. The first is the
intersection of all old queries empty outside the present request.
Only the upward closure of the feasible configurations is used here. -/
namespace Aloha.Poisson
open Geometry Finset
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w v : K → ℝ} {E : Multiset K → Prop}
  {f g : Multiset K → ℝ}

theorem mixed_mono (wn : 0 ≤ w) (vn : 0 ≤ v) {i j : ℕ}
    (h : ∀ x y, lives w x → lives v y → x.card = i → y.card = j → f (x+y) ≤ g (x+y)) :
    mixed w v f i j ≤ mixed w v g i j :=
  vol_mono wn (fun x p a => vol_mono vn (fun y q b => h x y p q a b))

omit [Fintype K] in
theorem Up.le_cons (h : Up E) (x : Multiset K) (k : K) :
    ind E x ≤ ind E (k ::ₘ x) := by
  by_cases a : E x
  · have t := h x {k} a
    rw [add_comm,Multiset.singleton_add] at t
    simp [ind,t,a]
  simpa only [ind,if_neg a] using (ind_nn E (k ::ₘ x))

theorem inc_left (wn : 0 ≤ w) (vn : 0 ≤ v) (up : Up E) (i j : ℕ) :
    size w*mixed w v (ind E) i j ≤ ((i:ℝ)+1)*mixed w v (ind E) (i+1) j := by
  rw [first,size,sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mixed_mono wn vn fun x y _ _ _ _ => up.le_cons (x+y) k) (wn k)

theorem inc_right (wn : 0 ≤ w) (vn : 0 ≤ v) (up : Up E) (i j : ℕ) :
    size v*mixed w v (ind E) i j ≤ ((j:ℝ)+1)*mixed w v (ind E) i (j+1) := by
  rw [second,size,sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mixed_mono wn vn fun x y _ _ _ _ => up.le_cons (x+y) k) (vn k)

theorem mixed0 (w v : K → ℝ) (f : Multiset K → ℝ) (i : ℕ) :
    mixed w v f i 0 = vol w i f := by simp [mixed,vol]

theorem extend_left (wn : 0 ≤ w) (vn : 0 ≤ v) (up : Up E) (d j : ℕ) :
    Volume.Extends d (size w) (fun i => mixed w v (ind E) (i+d) j) := by
  intro i
  simpa only [Nat.cast_add,Nat.add_right_comm i 1 d] using inc_left wn vn up (i+d) j

theorem extend_right (wn : 0 ≤ w) (vn : 0 ≤ v) (up : Up E) (d i : ℕ) :
    Volume.Extends d (size v) (fun j => mixed w v (ind E) i (j+d)) := by
  intro j
  simpa only [Nat.cast_add,Nat.add_right_comm j 1 d] using inc_right wn vn up i (j+d)

def inner (v : K → ℝ) (f : Multiset K → ℝ) (x : Multiset K) := U v fun y => f (x+y)

theorem positive_row (w : K → ℝ) (vn : 0 ≤ v) (b : Bdd f) (i : ℕ) :
    HasSum (fun j => mixed w v f i (j+1)) (vol w i (inner v f)-vol w i f) := by
  have t := (hasSum_nat_add_iff' 1).mpr (exchange vn b w i)
  rw [sum_range_one,mixed0] at t
  exact t

theorem row_sums (wn : 0 ≤ w) (vn : 0 ≤ v) (b : Bdd f) :
    HasSum (fun i => vol w (i+2) (inner v f)-vol w (i+2) f)
      (rest w (inner v f)-rest w f) :=
  ((summable_nat_add_iff 2).mpr (summable wn (bdd_split vn b))).hasSum.sub
    ((summable_nat_add_iff 2).mpr (summable wn b)).hasSum

/-- At fixed i, the exterior point can be deleted if and only if the
configuration of i points is already feasible. -/
theorem one_deletion (wn : 0 ≤ w) (v : K → ℝ) (up : Up E) (i : ℕ) :
    vol w i (fun x => vol v 1 (fun y => ind E (x+y)*ind E x)) =
      size v*vol w i (ind E) := by
  rw [← vol_mul]
  apply vol_congr wn
  intro x _ _
  rw [one,size,sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases q : E x
  · simp [ind,q,up x {k} q]
  simp [ind,q]

end
end Aloha.Poisson

namespace Aloha.Poisson
open Price Pricing Scalar
open scoped Classical
noncomputable section

/-- The coefficient bound now takes only the predicate of feasibility and
the two intensity measures. No auxiliary list of volumes is assumed. -/
theorem old_volumes {K : Type} [Fintype K] {w v : K → ℝ} {a h : ℝ} {n : Profile}
    {E : Multiset K → Prop} (wn : 0 ≤ w) (vn : 0 ≤ v) (up : Up E)
    (eq : size w + size v = a) (p : Prices a h n) :
    F0 n*vol w 2 (ind E) + upper a*vol w 3 (ind E) +
      (F1 n*mixed w v (ind E) 2 1 + (F1p n-F1 n)*size v*vol w 2 (ind E)) -
      h*rest w (inner v (ind E)) ≤ 0 := by
  have b := Bdd.indicator E
  have t := extend_left wn vn up 2 0
  simp only [mixed0] at t
  have u := inc_right wn vn up 2 0
  norm_num only [mixed0,Nat.cast_zero,zero_add,one_mul] at u
  have ws := size_nn wn
  have vs := size_nn vn
  have be : upper a ≤ h := by linarith [p.cap1,p.verified.basic.G1_nn]
  have z := Volume.oldCollision (size w) (size v) (F0 n) (F1 n) (F1p n) h (upper a)
    (fun i => vol w (i+2) (ind E)) (fun i j => mixed w v (ind E) (i+2) (j+1))
    (fun i => vol w (i+2) (inner v (ind E))-vol w (i+2) (ind E))
    (rest w (ind E)) (rest w (inner v (ind E))-rest w (ind E))
    ws vs p.nonneg be (vol_nn wn _ (fun x _ _ => ind_nn E x)) t u
    (fun _ => extend_right wn vn up 1 _) (extend_left wn vn up 2 1)
    ((summable_nat_add_iff 2).mpr (summable wn b)).hasSum
    (fun _ => positive_row w vn b _) (row_sums wn vn b) (by rw [eq]; exact p.old)
    (by
      have q := p.exp (size v) vs (by linarith)
      rw [show a - size v = size w by linarith,
          show a+2*size v = size w + 3*size v by linarith] at q
      exact q)
  norm_num only [show (0+2:ℕ) = 2 by rfl,show (1+2:ℕ) = 3 by rfl,show (0+1:ℕ) = 1 by rfl] at z
  linarith

#print axioms old_volumes
end
end Aloha.Poisson
