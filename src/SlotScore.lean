import Exhaustion

/-! The three scalar values being estimated are exactly the
one-slot score minus M. The score is at least -1 even on paths
which have not yet cleared by a deterministic truncation. -/
namespace Aloha.Reference
open Finset Poisson Price Normal Real
open scoped Classical
noncomputable section

variable [Schedule]

def slot (a b : ℝ) (k : ℕ) :=
  byCount (alpha*a - omegaP*(actualWeights.u a-actualWeights.z a))
    ((1+omegaP*kappa)+alpha*(a-1) - omegaP*(actualWeights.v a-actualWeights.z a+gain a (a-b)))
    (-omegaP*(-actualWeights.z a-payment a)) k

theorem scalar_link (a b : ℝ) (k : ℕ) :
    let n := Schedule.row a
    let h := Scalar.budget a n
    slot a b k - M = byCount (Scalar.g0 a h n) (Scalar.g1 a h n-omegaP*gain a (a-b)) (-h) k := by
  intro n h
  simp only [slot,byCount,h,n,Scalar.g0,Scalar.g1,Scalar.budget,Weights.z,actualWeights]
  split_ifs <;> ring

theorem log_nn {a : ℝ} (an : 0 ≤ a) : 0 ≤ actualWeights.z a := by
  rcases an.eq_or_lt with q|p
  · rw [← q]
    change 0 ≤ log (Z 0 (Schedule.row 0).ell0 (Schedule.row 0).ell1 (clock 0))
    rw [Schedule.zero.2.2,log_one]
  exact log_nonneg (one_le_Z p (clock_nn _))

omit [Schedule] in
theorem gain_le {a c : ℝ} (cn : 0 ≤ c) : gain a c ≤ 1 := by
  change (693/1000)*c*Clock.duration (15/10+c) (clock a) ≤ 1
  have p : 0 < 15/10+c := by linarith
  rw [Clock.dur_eq p]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (div_nonneg (exp_pos _).le p.le)) (by positivity))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p]
  linarith

theorem slot_floor {a b : ℝ} (an : 0 ≤ a) (ba : b ≤ a) (k : ℕ) : -1 ≤ slot a b k := by
  have z := log_nn an
  have l : actualWeights.u a ≤ 13 := (Schedule.logs a).1
  have u : actualWeights.v a ≤ 13 := (Schedule.logs a).2
  have p := Clock.cost_nn a
  have g := gain_le (a:=a) (sub_nonneg.mpr ba)
  have c := kappa_pos
  unfold slot byCount alpha omegaP
  split_ifs <;> linarith

namespace Word

variable {K J I : Type} [Fintype K] {w : K → ℝ} {S : Finset K}
    {P : Word K J I} {x : Multiset K}
def stepScore (P : Word K J I) (w : K → ℝ) (S : Finset K) (x : Multiset K) :=
  slot (size (part w S)) (P.newWidth w S x) (Poisson.count S x)

theorem step_floor (wn : 0 ≤ w) (P : Word K J I) (S : Finset K) (x : Multiset K) :
    -1 ≤ P.stepScore w S x :=
  slot_floor (size_nn (part_nn wn _))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => part_nn wn _ k)) _

theorem step_bdd (P : Word K J I) (w : K → ℝ) (S : Finset K) : Bdd (P.stepScore w S) := by
  let a := size (part w S)
  let f := fun T : Finset K =>
    (1+omegaP*kappa)+alpha*(a-1)-omegaP*(actualWeights.v a-actualWeights.z a +
      gain a (a-∑ k ∈ T, part w S k))
  obtain ⟨t,b⟩ := Finite.exists_max (fun t => |f t|)
  have g : Bdd (fun x : Multiset K =>
      f (univ.filter fun k => P.Open (k ::ₘ x.filter (· ∉ S)))) :=
    ⟨_,abs_nonneg _,fun _ => b _⟩
  exact (bdd_const _).ite (g.ite (bdd_const _) (fun x => Poisson.count S x = 1))
    (fun x => Poisson.count S x = 0)

def next₀ (P : Word K J I) (w : K → ℝ) (S : Finset K) :=
  let a := size (part w S)
  P.quiet S (actualWeights.u a-actualWeights.z a)
def next₁ (P : Word K J I) (w : K → ℝ) (S : Finset K) :=
  let a := size (part w S)
  P.deliver S (actualWeights.v a-actualWeights.z a)
def next₂ (P : Word K J I) (w : K → ℝ) (S : Finset K) :=
  P.collide S (-actualWeights.z (size (part w S)))

variable [Fintype J] [Fintype I]

theorem path₀ (h : P.Fresh S) (q : (P.next₀ w S).TrueWord x) :
    P.TrueWord x ∧ (P.next₀ w S).score w x = P.score w x + P.stepScore w S x := by
  obtain ⟨t,c⟩ := (P.true_quiet _ _ _).mp q
  exact ⟨t,by rw [next₀,score_idle w h,stepScore,c,slot,byCount]; norm_num; ring⟩

theorem path₁ (q : (P.next₁ w S).TrueWord x) :
    P.TrueWord x ∧ (P.next₁ w S).score w x = P.score w x + P.stepScore w S x := by
  obtain ⟨t,c⟩ := (P.true_delivery _ _ _).mp q
  exact ⟨t,by rw [next₁,score_success,stepScore,c,slot,byCount]; norm_num; ring⟩

theorem path₂ (h : P.Fresh S) (q : (P.next₂ w S).TrueWord x) :
    P.TrueWord x ∧ (P.next₂ w S).score w x = P.score w x + P.stepScore w S x := by
  obtain ⟨t,c⟩ := (P.true_collision _ _ _).mp q
  refine ⟨t,?_⟩
  rw [next₂,score_collision w h _ _ c,stepScore,slot,byCount,
    if_neg (by omega : Poisson.count S x ≠ 0),if_neg (by omega : Poisson.count S x ≠ 1)]
  ring

#print axioms path₂
end Word
#print axioms scalar_link
#print axioms slot_floor
end
end Aloha.Reference
