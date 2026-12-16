import Information
import Schedule

/-! Pathwise identities for the actual score. In particular the
terminal-word definition of b agrees with the one at the instant
of delivery. -/
namespace Aloha.Reference
open Finset Poisson Discrete Info Real Price Normal
open scoped Classical
noncomputable section

def actualWeights [Schedule] : Weights :=
  ⟨fun a => (Schedule.row a).ell0, fun a => (Schedule.row a).ell1,
    Schedule.zero.1,Schedule.zero.2.1⟩

namespace Word
variable {K J I : Type} {P : Word K J I} {S : Finset K}

theorem preserved (h : P.Fresh S) (x : Multiset K) (j : J) :
    Poisson.count S (x.filter (· ∉ P.success j)) = Poisson.count S x := by
  rw [Poisson.count,Poisson.count,Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  exact fun k _ => ⟨fun q => q.1,fun t => ⟨t, disjoint_left.mp (h.2 j) t⟩⟩

theorem same_positions (h : P.Fresh S) (x : Multiset K) (j : J) (l : ℝ)
    (q : 2 ≤ Poisson.count S x) :
    (P.collide S l).Open (k ::ₘ x.filter (· ∉ P.success j)) ↔
      P.Open (k ::ₘ x.filter (· ∉ P.success j)) := by
  have t := preserved h x j
  rw [collision_iff,and_iff_right_iff_imp]
  intro _
  rw [← Multiset.singleton_add,count_add,t]
  omega

variable [Fintype K] (w : K → ℝ)

def newWidth (P : Word K J I) (S : Finset K) (x : Multiset K) :=
  ∑ k with P.Open (k ::ₘ x.filter (· ∉ S)), part w S k

theorem same_width (h : P.Fresh S) (x : Multiset K) (j : J) (l : ℝ)
    (q : 2 ≤ Poisson.count S x) : (P.collide S l).width w x j = P.width w x j := by
  unfold width
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [positions,mem_filter,mem_univ,true_and]
  exact same_positions h x j l q

variable [Fintype J]

def cleared (P : Word K J I) := size (part w P.idle)+∑ j, size (part w (P.success j))

theorem all_cleared (s : P.Separated) (h : P.Over w) : P.cleared w = size w := by
  unfold cleared
  have t : size (∑ j, part w (P.success j)) = ∑ j, size (part w (P.success j)) := by
    simp only [size,Finset.sum_apply]
    rw [sum_comm]
  rw [← t,projection s h,add_comm,← size_add,cut]

variable [Fintype I]

def score (P : Word K J I) (x : Multiset K) :=
  (1+omegaP*kappa)*Fintype.card J + alpha*(P.cleared w-Fintype.card J)-omegaP*P.information w x

theorem score_bdd (P : Word K J I) : Bdd (P.score w) := by
  unfold score
  simp only [sub_eq_add_neg,← neg_mul]
  exact (bdd_const _).add ((bdd_const _).mul (P.bounded w))

theorem score_idle (h : P.Fresh S) (l : ℝ) (x : Multiset K) :
    (P.quiet S l).score w x = P.score w x + alpha*size (part w S)-omegaP*l := by
  have c : (P.quiet S l).cleared w = P.cleared w+size (part w S) := by
    unfold cleared
    simp only [quiet,part_size,sum_union h.1.symm]
    ring
  have e : (P.quiet S l).information w x = P.information w x+l := by
    unfold information
    have r (j : J) : (P.quiet S l).width w x j = P.width w x j := rfl
    simp only [r]
    simp only [quiet]
    ring
  rw [score,score,c,e]
  ring

theorem score_success (P : Word K J I) (S : Finset K) (l : ℝ) (x : Multiset K) :
    let a := size (part w S)
    (P.deliver S l).score w x = P.score w x+(1+omegaP*kappa)+alpha*(a-1)
      -omegaP*(l+gain a (a-P.newWidth w S x)) := by
  intro a
  have c : (P.deliver S l).cleared w = P.cleared w+a := by
    rw [cleared,Fintype.sum_option,cleared]
    simp only [deliver,Option.elim_none,Option.elim_some,a]
    ring
  have e : (P.deliver S l).information w x =
      P.information w x+l+gain a (a-P.newWidth w S x) := by
    have r (j : J) : (P.deliver S l).width w x (some j) = P.width w x j := rfl
    have t : (P.deliver S l).width w x none = P.newWidth w S x := rfl
    rw [information,Fintype.sum_option,information]
    simp only [r,t]
    simp only [deliver,Option.elim_none,Option.elim_some,a]
    ring
  rw [score,score,c,e,Fintype.card_option]
  push_cast
  ring

theorem score_collision (h : P.Fresh S) (l : ℝ) (x : Multiset K)
    (q : 2 ≤ Poisson.count S x) :
    (P.collide S l).score w x = P.score w x-omegaP*(l-payment (size (part w S))) := by
  have c : (P.collide S l).cleared w = P.cleared w := rfl
  have e : (P.collide S l).information w x =
      P.information w x+l-payment (size (part w S)) := by
    have r (j : J) := same_width w h x j l q
    rw [information,Fintype.sum_option,information]
    simp only [r]
    simp only [collide,Option.elim_none,Option.elim_some]
    ring
  rw [score,score,c,e]
  ring

#print axioms score_success
#print axioms score_collision
end Word
end
end Aloha.Reference
