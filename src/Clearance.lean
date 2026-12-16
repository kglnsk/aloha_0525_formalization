import Rendering

/-! The stopping-time reduction for arbitrary measurable queries
on an arbitrary finite measure space. Only the finite-horizon
upper bound on the running scores is still a premise in `reduce`. -/
namespace Aloha.Reference.Policy
open MeasureTheory Finset Poisson Real Filter Topology
open scoped Classical
noncomputable section

variable {X : Type} [MeasurableSpace X] (plan : Policy X) (μ : Measure X)
    [IsFiniteMeasure μ]

def openAt (n k : ℕ) (y : Multiset (tags n)) := 1-(plan.program μ n false k).finished y
omit [IsFiniteMeasure μ] in
theorem bdd_open (n k : ℕ) : Bdd (plan.openAt μ n k) := by
  let t := plan.program μ n false k
  change Bdd (fun x => 1-t.evalPath 0 1 x)
  simpa only [neg_one_mul,← sub_eq_add_neg] using
    (bdd_const 1).add ((bdd_const (-1)).mul (t.path_bdd 0 1))

theorem open_all {n k : ℕ} (p : k ≤ n) (x : Multiset X) :
    plan.alive μ k x = plan.openAt μ n k (x.map (plan.mask (words [] n)).tag) := by
  rw [alive,plan.common μ p]
  rfl

theorem at_open {n k : ℕ} (p : k ≤ n) :
    plan.survival μ k = exp (-size (plan.W μ n))*U (plan.W μ n) (plan.openAt μ n k) := by
  rw [survival,show plan.alive μ k = _ from funext (plan.open_all μ p)]
  exact Poisson.Partition.expectation _ _ _

theorem alive_decreases : Antitone (plan.survival μ) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [plan.at_open μ (le_refl (n+1)),plan.at_open μ (Nat.le_succ n)]
  refine mul_le_mul_of_nonneg_left (U_mono (Poisson.Partition.nn _ _) (plan.bdd_open μ _ _)
    (plan.bdd_open μ _ _) ?_) (exp_pos _).le
  intro y u
  obtain ⟨x,e⟩ := (plan.mask (words [] (n+1))).lift μ u
  rw [← e,← plan.open_all μ (le_refl _),← plan.open_all μ (Nat.le_succ _)]
  exact sub_le_sub_left (plan.complete μ x n _ _) _

variable [Schedule]

theorem prob (n : ℕ) : (plan.horizon μ n).survival = plan.survival μ n := by
  let w := plan.W μ n
  let t := plan.program μ n true n
  let m := plan.program μ n false n
  have wn : 0 ≤ w := Poisson.Partition.nn _ _
  have g : U w t.finished = U w m.finished :=
    U_congr wn fun _ h => Program.trimmed _ _ wn _ _ _ h 0 1
  change 1-t.p w actualWeights = _
  rw [Tree.p_eq wn,g,plan.at_open μ (le_refl n)]
  change 1-exp (-size w)*U w m.finished = exp (-size w)*U w (fun x => 1-m.finished x)
  simp_rw [sub_eq_add_neg,← neg_one_mul (m.finished _)]
  rw [U_plus wn (bdd_const 1) ((bdd_const (-1)).mul (show Bdd m.finished from m.path_bdd 0 1)),U_mul,U_const,
    one_mul,mul_add,exp_neg,inv_mul_cancel₀ (exp_pos _).ne']
  ring

theorem duration (n : ℕ) :
    (plan.horizon μ n).time = ∑ k ∈ range n, plan.survival μ k := by
  change (plan.program μ n true n).time (plan.W μ n) = _
  have wn : 0 ≤ plan.W μ n := Poisson.Partition.nn _ _
  rw [Tree.time_eq wn]
  change exp (-size (plan.W μ n))*U (plan.W μ n) ((plan.program μ n true n).evalPath 1 0) = _
  rw [← plan.at_mean μ]
  have e : (fun x => plan.run μ x 1 0 n Set.univ []) = fun x =>
      ∑ k ∈ range n, plan.openAt μ n k (x.map (plan.mask (words [] n)).tag) := by
    funext x
    rw [count_slots]
    exact sum_congr rfl fun k hk => plan.open_all μ (mem_range.mp hk).le x
  rw [e,(plan.mask (words [] n)).expectation μ (fun y => ∑ k ∈ range n, plan.openAt μ n k y),
    U_sum (Poisson.Partition.nn _ _) _ (plan.openAt μ n) (fun k _ => plan.bdd_open μ n k),mul_sum]
  exact sum_congr rfl fun k hk => (plan.at_open μ (mem_range.mp hk).le).symm

theorem integrable (p : Summable (plan.survival μ)) :
    Frontier.Integrable (plan.horizon μ) := by
  refine ⟨plan.depth μ,?_,?_⟩
  · intro i j h
    dsimp only
    rw [prob,prob]
    exact plan.alive_decreases μ h
  simp_rw [prob]
  exact p

/-- All stochastic assumptions except finite expected clearance time
are eliminated from this reduction. The bound is still conditional
on a finite-tree score inequality. -/
theorem reduce (p : Summable (plan.survival μ)) {loss : ℕ → ℝ}
    (vanishes : Tendsto loss atTop (𝓝 0))
    (localBound : ∀ n, (plan.horizon μ n).raw ≤ Price.M*(plan.horizon μ n).time + loss n) :
    40*μ.real Set.univ ≤ 21*plan.mean μ := by
  have q (n : ℕ) : (plan.horizon μ n).time =
      ∑ k ∈ range n, (plan.horizon μ k).survival := by
    simp_rw [duration,prob]
  have t := (plan.integrable μ p).reduce q vanishes localBound
  simpa only [Frontier.meanTime,prob,mean] using t

#print axioms prob
#print axioms duration
#print axioms reduce
end
end Aloha.Reference.Policy
