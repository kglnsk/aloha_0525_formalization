import ScorePath

/-! The three true outcomes partition the configurations of a prefix.
Consequently any nonnegative statistic can be summed over an arbitrary
antichain with possible omissions. -/
namespace Aloha.Reference
open Finset Poisson Real Price Normal
open scoped Classical
noncomputable section

variable {K J I : Type}

namespace Word
variable (P : Word K J I)
theorem true_quiet (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.quiet S l).TrueWord x ↔ P.TrueWord x ∧ Poisson.count S x = 0 := by
  rw [TrueWord,idle_iff]
  change (P.Cleared x ∧ _) ∧ (∀ j, Poisson.count (P.success j) x = 1) ∧ P.Open x ↔ _
  unfold TrueWord
  tauto

theorem true_delivery (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.deliver S l).TrueWord x ↔ P.TrueWord x ∧ Poisson.count S x = 1 := by
  unfold TrueWord
  rw [Option.forall]
  change P.Cleared x ∧ (_ ∧ ∀ j, Poisson.count (P.success j) x = 1) ∧ P.Open x ↔ _
  tauto

theorem true_collision (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.collide S l).TrueWord x ↔ P.TrueWord x ∧ 2 ≤ Poisson.count S x := by
  rw [TrueWord,collision_iff]
  change P.Cleared x ∧ (∀ j, Poisson.count (P.success j) x = 1) ∧ _ ↔ _
  unfold TrueWord
  tauto

theorem partition (S : Finset K) (a b c : ℝ) (x : Multiset K) :
    ind (P.quiet S a).TrueWord x + ind (P.deliver S b).TrueWord x +
      ind (P.collide S c).TrueWord x = ind P.TrueWord x := by
  by_cases q : P.TrueWord x
  · have t : Poisson.count S x = 0 ∨ Poisson.count S x = 1 ∨ 2 ≤ Poisson.count S x := by omega
    rcases t with o|o|o <;>
      simp [ind,true_quiet,true_delivery,true_collision,q,o]
    split_ifs <;> first | omega | norm_num
  simp [ind,true_quiet,true_delivery,true_collision,q]

variable [Fintype K] (w : K → ℝ)
def integral (f : Multiset K → ℝ) := exp (-size w)*U w (fun x => ind P.TrueWord x*f x)
def probability := P.integral w (fun _ => 1)
theorem integral_nonneg (wn : 0 ≤ w) {f : Multiset K → ℝ} (p : ∀ x, 0 ≤ f x) :
    0 ≤ P.integral w f :=
  mul_nonneg (exp_pos _).le (U_nn wn fun x _ => mul_nonneg (ind_nn _ _) (p x))

theorem integral_const (c : ℝ) : P.integral w (fun _ => c) = c*P.probability w := by
  simp only [probability,integral,mul_one,U_mul_right]
  ring

theorem integral_plus {f g : Multiset K → ℝ} (wn : 0 ≤ w) (p : Bdd f) (q : Bdd g) :
    P.integral w (fun x => f x+g x) = P.integral w f + P.integral w g := by
  simp only [integral,mul_add,U_plus wn ((Bdd.indicator _).mul p) ((Bdd.indicator _).mul q)]

theorem integral_scale (f : Multiset K → ℝ) (a : ℝ) :
    P.integral w (fun x => a*f x) = a*P.integral w f := by
  unfold integral
  simp_rw [mul_left_comm _ a,U_mul]
  ring

theorem conservation (wn : 0 ≤ w) {f : Multiset K → ℝ} (b : Bdd f) (S : Finset K) (u v l : ℝ) :
    (P.quiet S u).integral w f+(P.deliver S v).integral w f+(P.collide S l).integral w f =
      P.integral w f := by
  have t (E : Multiset K → Prop) := (Bdd.indicator E).mul b
  unfold integral
  rw [← mul_add,← mul_add,← U_plus wn (t _) (t _),← U_plus wn ((t _).add (t _)) (t _)]
  simp_rw [← add_mul,partition]

@[simp] theorem initial (f : Multiset K → ℝ) :
    (empty K).integral w f = exp (-size w)*U w f := by
  simp [integral,empty,TrueWord,ind,Cleared,Open,Poisson.count]

end Word

namespace Tree
variable [Fintype K] (w : K → ℝ) (W : Weights)

theorem true_bound (wn : 0 ≤ w) {f : Multiset K → ℝ} (b : Bdd f)
    (p : ∀ x, 0 ≤ f x) (t : Tree K) {U V : Type} [Fintype U] [Fintype V] (P : Word K U V) :
    t.collect w W (fun Q => Q.integral w f) P ≤ P.integral w f := by
  induction t generalizing U V with
  | omitLeaf => exact P.integral_nonneg w wn p
  | done => exact le_rfl
  | ask S l m r il im ir =>
    rw [collect]
    exact (add_le_add (add_le_add (il _) (im _)) (ir _)).trans_eq (P.conservation w wn b S _ _ _)

theorem leaves (wn : 0 ≤ w) {f : Multiset K → ℝ} (b : Bdd f) (p : ∀ x, 0 ≤ f x)
    (t : Tree K) : t.run w W (fun P => P.integral w f) ≤ exp (-size w)*U w f :=
  (true_bound w W wn b p t (Word.empty K)).trans_eq (Word.initial w f)

end Tree
end
end Aloha.Reference
