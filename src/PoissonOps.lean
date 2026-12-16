import PoissonSplit

/-! Useful operations on bounded integrands and Poisson volumes. -/
namespace Aloha.Poisson
open Finset Real
open scoped Classical
noncomputable section

variable {A K I : Type} {p q : A → ℝ}
theorem Bdd.mul (h : Bdd p) (e : Bdd q) : Bdd (fun x => p x*q x) := by
  obtain ⟨B,n,b⟩ := h
  obtain ⟨D,m,d⟩ := e
  exact ⟨B*D,by positivity,fun x => by
    rw [abs_mul]
    exact mul_le_mul (b x) (d x) (abs_nonneg _) n⟩
theorem Bdd.add (h : Bdd p) (e : Bdd q) : Bdd (fun x => p x+q x) := by
  obtain ⟨B,n,b⟩ := h
  obtain ⟨D,m,d⟩ := e
  exact ⟨B+D,by positivity,fun x => (abs_add_le _ _).trans (add_le_add (b x) (d x))⟩
theorem Bdd.ite (h : Bdd p) (e : Bdd q) (P : A → Prop) [DecidablePred P] :
    Bdd (fun x => if P x then p x else q x) := by
  obtain ⟨B,n,b⟩ := h
  obtain ⟨D,m,d⟩ := e
  refine ⟨max B D,le_max_of_le_left n,fun x => ?_⟩
  dsimp only
  split
  · exact le_max_of_le_left (b x)
  · exact le_max_of_le_right (d x)

def ind (E : A → Prop) (x : A) : ℝ := if E x then 1 else 0
theorem Bdd.indicator (E : A → Prop) : Bdd (ind E) :=
  (bdd_const 1).ite (bdd_const 0) E
theorem ind_nn (E : A → Prop) (x : A) : 0 ≤ ind E x := by unfold ind; split <;> norm_num

variable [Fintype K] {w v : K → ℝ} {f g : Multiset K → ℝ}

theorem vol_plus (w : K → ℝ) (n : ℕ) (f g : Multiset K → ℝ) :
    vol w n (fun x => f x+g x) = vol w n f+vol w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [vol,vol,vol,← add_div,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [ih (fun x => f (k ::ₘ x)) (fun x => g (k ::ₘ x)),mul_add]

theorem U_nn (wn : 0 ≤ w) (h : ∀ x, lives w x → 0 ≤ f x) : 0 ≤ U w f :=
  tsum_nonneg (fun _ => vol_nn wn _ (fun x hx _ => h x hx))

theorem U_plus (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g) :
    U w (fun x => f x+g x) = U w f+U w g := by
  simp only [U,vol_plus]
  exact (summable wn hf).tsum_add (summable wn hg)

theorem U_sum (wn : 0 ≤ w) (s : Finset I) (f : I → Multiset K → ℝ) (b : ∀ i ∈ s, Bdd (f i)) :
    U w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, U w (f i) := by
  simp only [U,vol_sum]
  exact (hasSum_sum (s:=s) (fun i hi => (summable wn (b i hi)).hasSum)).tsum_eq

theorem U_mul_right (w : K → ℝ) (c : ℝ) (f : Multiset K → ℝ) :
    U w (fun x => f x*c) = U w f*c := by
  simp_rw [mul_comm _ c,U_mul]

def rest (w : K → ℝ) (f : Multiset K → ℝ) := ∑' n, vol w (n+2) f

theorem pieces (wn : 0 ≤ w) (b : Bdd f) :
    U w f = f 0 + vol w 1 f + rest w f := by
  have t := (summable wn b).sum_add_tsum_nat_add 2
  rw [sum_range_succ,sum_range_one] at t
  exact t.symm

def byCount (u v z : ℝ) (k : ℕ) := if k = 0 then u else if k = 1 then v else z

theorem bdd_byCount (u v z : ℝ) (s : A → ℕ) : Bdd (fun x => byCount u v z (s x)) :=
  (bdd_const u).ite ((bdd_const v).ite (bdd_const z) (fun x => s x = 1)) (fun x => s x = 0)

theorem volume_weight (w : K → ℝ) (wn : 0 ≤ w) (n : ℕ) (r : ℕ → ℝ) (f : Multiset K → ℝ) :
    vol w n (fun x => r x.card*f x) = r n*vol w n f := by
  rw [← vol_mul]
  exact vol_congr wn fun _ _ e => by rw [e]

theorem weighted (wn : 0 ≤ w) (b : Bdd f) (u v z : ℝ) :
    U w (fun x => byCount u v z x.card*f x) = u*f 0+v*vol w 1 f+z*rest w f := by
  rw [pieces wn ((bdd_byCount u v z Multiset.card).mul b),volume_weight w wn]
  have e : ∀ n : ℕ, byCount u v z (n+2) = z := by intro n; simp [byCount]
  simp_rw [rest,volume_weight w wn,e,tsum_mul_left]
  simp only [Multiset.card_zero,byCount,if_true,one_ne_zero,if_false]

theorem rest_const (wn : 0 ≤ w) :
    rest w (fun _ => 1) = exp (size w) - 1 - size w := by
  have h := pieces wn (bdd_const 1)
  rw [U_const,vol_const] at h
  simp [coeff] at h
  linarith

#print axioms weighted
end
end Aloha.Poisson
