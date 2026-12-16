import Mathlib.Algebra.BigOperators.Field
import Extensions
import Mathlib.Data.Multiset.AddSub

/-! Poisson integration on a finite partition, with no restriction
on the number of points. U omits the common exponential factor.
Multiplicities on a single atom are retained in a multiset. -/
namespace Aloha.Poisson
open Finset Real
noncomputable section

variable {K : Type} [Fintype K]

def vol (w : K → ℝ) : ℕ → (Multiset K → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (∑ k, w k * vol w n (fun x => f (k ::ₘ x)))/((n:ℝ)+1)
def U (w : K → ℝ) (f : Multiset K → ℝ) := ∑' n, vol w n f
def size (w : K → ℝ) := ∑ k, w k
def coeff (a : ℝ) (n : ℕ) := a^n/n.factorial
def lives (w : K → ℝ) (x : Multiset K) : Prop := ∀ k ∈ x, w k ≠ 0

def Bdd {A : Type} (f : A → ℝ) : Prop := ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B
theorem bdd_const {A : Type} (b : ℝ) : Bdd (fun _ : A => b) := ⟨|b|,abs_nonneg _,fun _ => le_rfl⟩
theorem Bdd.comp {A B : Type} {f : B → ℝ} (h : Bdd f) (g : A → B) :
    Bdd (fun x => f (g x)) := by
  obtain ⟨b,n,p⟩ := h
  exact ⟨b,n,fun x => p (g x)⟩

variable {w : K → ℝ} {f g : Multiset K → ℝ}

theorem size_nn (w0 : 0 ≤ w) : 0 ≤ size w := sum_nonneg fun k _ => w0 k
theorem size_add (w v : K → ℝ) : size (w+v) = size w+size v := by
  simp [size,sum_add_distrib]
omit [Fintype K] in
theorem lives_zero (w : K → ℝ) : lives w 0 := by simp [lives]
omit [Fintype K] in
theorem lives_cons {x : Multiset K} {k : K} (h : lives w x) (q : w k ≠ 0) : lives w (k ::ₘ x) := by
  simpa [lives] using And.intro q h
omit [Fintype K] in
theorem lives_add {x y : Multiset K} (h : lives w x) (p : lives w y) : lives w (x+y) := by
  intro k hk
  exact (Multiset.mem_add.mp hk).elim (h k) (p k)

theorem one (w : K → ℝ) (f : Multiset K → ℝ) :
    vol w 1 f = ∑ k, w k * f {k} := by simp [vol]

theorem vol_mul (w : K → ℝ) (n : ℕ) (c : ℝ) (f : Multiset K → ℝ) :
    vol w n (fun x => c*f x) = c*vol w n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [vol,vol,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [ih (fun x => f (k ::ₘ x))]; ring

theorem vol_sum (w : K → ℝ) (n : ℕ) {I : Type} (s : Finset I) (f : I → Multiset K → ℝ) :
    vol w n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, vol w n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [vol]
    have a (k : K) := ih (fun i x => f i (k ::ₘ x))
    simp_rw [a,mul_sum,vol]
    rw [sum_comm,← sum_div]

theorem vol_mono (w0 : 0 ≤ w) {n : ℕ}
    (h : ∀ x, lives w x → x.card = n → f x ≤ g x) :
    vol w n f ≤ vol w n g := by
  induction n generalizing f g with
  | zero => exact h 0 (lives_zero _) rfl
  | succ n ih =>
    rw [vol,vol]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun k _ => ?_
    by_cases q : w k = 0
    · simp [q]
    apply mul_le_mul_of_nonneg_left _ (w0 k)
    apply ih
    intro x hx c
    exact h _ (lives_cons hx q) (by rw [Multiset.card_cons,c])

theorem vol_congr (w0 : 0 ≤ w) {n : ℕ}
    (h : ∀ x, lives w x → x.card = n → f x = g x) :
    vol w n f = vol w n g :=
  le_antisymm (vol_mono w0 (fun x l e => (h x l e).le)) (vol_mono w0 (fun x l e => (h x l e).ge))

theorem vol_const (w : K → ℝ) (n : ℕ) (c : ℝ) :
    vol w n (fun _ => c) = c*coeff (size w) n := by
  induction n with
  | zero => simp [vol,coeff]
  | succ n ih =>
    rw [vol]
    simp_rw [ih,← sum_mul]
    unfold coeff size
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    rw [div_eq_mul_inv _ ((_+1)*_),mul_inv_rev]
    ring

theorem vol_nn (w0 : 0 ≤ w) (n : ℕ) (h : ∀ x, lives w x → x.card = n → 0 ≤ f x) :
    0 ≤ vol w n f := by
  apply le_trans _ (vol_mono (f:=fun _ => 0) w0 h)
  simp [vol_const]

theorem vol_bound (w0 : 0 ≤ w) {B : ℝ} (h : ∀ x, |f x| ≤ B) (n : ℕ) :
    |vol w n f| ≤ B*coeff (size w) n := by
  have p := vol_mono (g:=fun _ => B) (n:=n) w0 (fun x _ _ => (abs_le.mp (h x)).2)
  have q := vol_mono (f:=fun _ => -B) (n:=n) w0 (fun x _ _ => (abs_le.mp (h x)).1)
  rw [vol_const] at p q
  exact abs_le.mpr ⟨by linarith,p⟩

theorem summable (w0 : 0 ≤ w) (h : Bdd f) : Summable (fun n => vol w n f) := by
  obtain ⟨B,_,b⟩ := h
  exact Summable.of_norm_bounded ((Volume.expSeries (size w)).summable.mul_left B)
    (fun n => by rw [Real.norm_eq_abs]; exact vol_bound w0 b n)

theorem U_const (w : K → ℝ) (c : ℝ) : U w (fun _ => c) = c*exp (size w) := by
  simp only [U,vol_const]
  exact ((Volume.expSeries _).mul_left c).tsum_eq

theorem U_mono (w0 : 0 ≤ w) (hf : Bdd f) (hg : Bdd g)
    (h : ∀ x, lives w x → f x ≤ g x) : U w f ≤ U w g :=
  (summable w0 hf).tsum_le_tsum (fun _ => vol_mono w0 (fun x l _ => h x l)) (summable w0 hg)

theorem U_congr (w0 : 0 ≤ w) (h : ∀ x, lives w x → f x = g x) : U w f = U w g :=
  tsum_congr fun _ => vol_congr w0 fun x l _ => h x l

theorem U_bound (w0 : 0 ≤ w) {B : ℝ} (h : ∀ x, |f x| ≤ B) :
    |U w f| ≤ B*exp (size w) := by
  have n : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have b : Bdd f := ⟨B,n,h⟩
  have u := U_mono w0 b (bdd_const B) (fun x _ => (abs_le.mp (h x)).2)
  have l := U_mono w0 (bdd_const (-B)) b (fun x _ => (abs_le.mp (h x)).1)
  rw [U_const] at l u
  exact abs_le.mpr ⟨by linarith,u⟩

theorem U_mul (w : K → ℝ) (c : ℝ) (f : Multiset K → ℝ) :
    U w (fun x => c*f x) = c*U w f := by
  simp_rw [U,vol_mul,tsum_mul_left]

#print axioms summable
end
end Aloha.Poisson
