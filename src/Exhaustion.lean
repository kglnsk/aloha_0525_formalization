import CountBias

/-! Limit along arbitrary finite frontiers. The finite partition and
the number of terminal words can both change with the horizon.
No limiting assumption on expected successful transmissions is used. -/
namespace Aloha.Reference
open Finset Poisson Real Price Normal Filter Topology
noncomputable section

structure Frontier (A : ℝ) (W : Weights) where
  Atom : Type
  finite : Fintype Atom
  w : Atom → ℝ
  wn : 0 ≤ w
  size_eq : @Poisson.size Atom finite w = A
  tree : Tree Atom
  legal : @Tree.legal Atom finite w W tree Empty Empty (Word.empty Atom)

namespace Frontier
variable {A : ℝ} {W : Weights} (F : Frontier A W)

def mass := letI := F.finite; F.tree.p F.w W
def info := letI := F.finite; F.tree.info F.w W
def score := letI := F.finite; F.tree.score F.w W

theorem finite_info (L : ℕ) :
    (1-(lam-1)*A)*F.mass + log lam*(partialMean A L - L*(1-F.mass))+F.info ≤ 1 := by
  let := F.finite
  have t := mul_le_mul_of_nonneg_left (F.tree.missing F.w W F.wn F.legal L)
    (log_nonneg (by norm_num [lam] : 1 ≤ lam))
  have g := F.tree.info_le F.w W F.wn F.legal
  rw [F.size_eq] at t g
  unfold mass info
  linarith only [t,g]

theorem finite_score (L : ℕ) :
    Tree.c₀ A*F.mass+Tree.c₁*(partialMean A L-L*(1-F.mass))-omegaP ≤ F.score := by
  let := F.finite
  have p := F.tree.score_leaves F.w W F.wn F.legal L
  rw [F.size_eq] at p
  exact p

variable (T : ℕ → Frontier A W)

def Exhausts := Tendsto (fun n => (T n).mass) atTop (𝓝 1)

/-- Information inequality after exhaustion by finite subtrees. -/
theorem information (full : Exhausts T) {I : ℝ}
    (conv : Tendsto (fun n => (T n).info) atTop (𝓝 I)) : I ≤ kappa*A := by
  have h (L : ℕ) : (1-(lam-1)*A)*1 + log lam*partialMean A L + I ≤ 1 := by
    have d := full.sub_const 1
    have z := ((full.const_mul (1-(lam-1)*A)).add
      (((d.const_mul (L:ℝ)).const_add (partialMean A L)).const_mul (log lam))).add conv
    simp only [sub_self,mul_zero,add_zero] at z
    apply le_of_tendsto z (Eventually.of_forall fun n => ?_)
    linarith only [(T n).finite_info L]
  have z := (((partial_tendsto A).const_mul (log lam)).const_add
    ((1-(lam-1)*A)*1)).add_const I
  have r := le_of_tendsto z (Eventually.of_forall h)
  unfold kappa
  linarith only [r]

/-- It suffices to control the scores from above. They need not
converge, nor do we need to assume their uniform integrability. -/
theorem upper_controls (full : Exhausts T) {b : ℕ → ℝ} {B : ℝ}
    (bound : ∀ n, (T n).score ≤ b n) (conv : Tendsto b atTop (𝓝 B)) : A ≤ B := by
  have h (L : ℕ) : Tree.c₀ A*1+Tree.c₁*partialMean A L-omegaP ≤ B := by
    have d := full.sub_const 1
    have z := ((full.const_mul (Tree.c₀ A)).add
      (((d.const_mul (L:ℝ)).const_add (partialMean A L)).const_mul Tree.c₁)).sub_const omegaP
    simp only [sub_self,mul_zero,add_zero] at z
    apply le_of_tendsto_of_tendsto z conv (Eventually.of_forall fun n => ?_)
    linarith only [(T n).finite_score L,bound n]
  have z := (((partial_tendsto A).const_mul Tree.c₁).const_add (Tree.c₀ A*1)).sub_const omegaP
  have r := le_of_tendsto z (Eventually.of_forall h)
  unfold Tree.c₀ Tree.c₁ at r
  linarith only [r]

theorem base_score (full : Exhausts T) {B : ℝ}
    (conv : Tendsto (fun n => (T n).score) atTop (𝓝 B)) : A ≤ B :=
  upper_controls T full (fun _ => le_rfl) conv

#print axioms information
#print axioms base_score
end Frontier
end
end Aloha.Reference
