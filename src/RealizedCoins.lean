import TeamCoins
import ActualHistory
import CanonicalPoisson

/-! A joint law for the next attempts, conditional on the actual
public history and the private records of any specified packets that
are still active. The formula includes impossible conditioning events. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


namespace Adaptive
variable {n : ℕ} (g : Adaptive Ω X) (ω : Ω) (x : Fin n → X)
    (h : History) (b : Fin n → List Bool) (S : Finset (Fin n))

def tagged (u : Fin n → Tape) := cloud univ fun i => (x i, u i)

def records : Set (Fin n → Tape) := {u |
  (g.policy ω).feedback [] (fun _ => tagged x u) h.length = h ∧
  ∀ i ∈ S, (x i,u i) ∈ (g.policy ω).uncovered h ∧ g.localHist ω (x i) (u i) h = b i}

theorem records_meas : MeasurableSet (g.records ω x h b S) := by
  have v : Observable (tagged x) := by
    refine (Canonical.observed (X × Tape)).comp (f := fun u : Fin n → Tape =>
      ⟨n,fun i => (x i,u i)⟩) ?_
    exact (Canonical.inject_meas n).comp (measurable_pi_lambda _ fun i =>
      measurable_const.prodMk (measurable_pi_apply i))
  refine ((g.policy ω).feedback_meas v h.length [] h).inter ?_
  have e : {u : Fin n → Tape | ∀ i ∈ S, (x i,u i) ∈ (g.policy ω).uncovered h ∧
        g.localHist ω (x i) (u i) h = b i} =
      ⋂ i ∈ S, {u | (x i,u i) ∈ (g.policy ω).uncovered h ∧
        g.localHist ω (x i) (u i) h = b i} := by ext; simp
  change MeasurableSet {u : Fin n → Tape | ∀ i ∈ S, (x i,u i) ∈ (g.policy ω).uncovered h ∧
    g.localHist ω (x i) (u i) h = b i}
  rw [e]
  refine MeasurableSet.biInter S.countable_toSet fun i _ => ?_
  have t : Measurable (fun u : Fin n → Tape => (x i,u i)) :=
    measurable_const.prodMk (measurable_pi_apply i)
  exact (t ((g.policy ω).uncovered_meas h)).inter
    ((measurable_prodMk_left.comp t) (g.history_fiber h (b i)))

theorem records_past : Coins.Past h.length (g.records ω x h b S) := by
  intro u v e
  have a (j : History) (l : j.length < h.length) (i : Fin n) :
      (x i,u i) ∈ (g.policy ω).query j ↔ (x i,v i) ∈ (g.policy ω).query j := by
    have d := g.past ω (x i) (u i) (v i) j fun t t' => e i t (t'.trans l)
    simp only [policy,Set.mem_ofPred,send,d,e i j.length l]
  have z := (g.policy ω).feedback_dep (g.policy ω) (fun i => (x i,u i)) (fun i => (x i,v i))
    h.length [] univ (by simpa only [List.length_nil,zero_add] using a)
  have f (i : Fin n) := (g.policy ω).uncovered_dep (g.policy ω) (x i,u i) (x i,v i) h (fun j l => a j l i)
  have c (i : Fin n) := g.past ω (x i) (u i) (v i) h (e i)
  simp only [records,Set.mem_ofPred,tagged,z,f,c]

/-- Every specified binary pattern has its product probability
on the event that the selected packets are still active and have
these local histories, and that this public word was observed. -/
theorem next_attempts (d : Fin n → Bool) :
    samples coins n (g.records ω x h b S ∩
      {u | ∀ i ∈ S, ((x i,u i) ∈ (g.policy ω).query h ↔ d i = true)}) =
      samples coins n (g.records ω x h b S) *
        ∏ i ∈ S, (if d i then ENNReal.ofReal (g.prob ω h (b i) (x i))
          else 1 - ENNReal.ofReal (g.prob ω h (b i) (x i))) := by
  let T (i : Fin n) := if d i then Set.Iio (g.prob ω h (b i) (x i))
    else (Set.Iio (g.prob ω h (b i) (x i)))ᶜ
  have mt (i : Fin n) : MeasurableSet (T i) := by
    unfold T; split; exact measurableSet_Iio; exact measurableSet_Iio.compl
  have e (i : Fin n) : uniform01 (T i) = if d i then ENNReal.ofReal (g.prob ω h (b i) (x i))
      else 1 - ENNReal.ofReal (g.prob ω h (b i) (x i)) := by
    unfold T; split
    · exact uniform01_lt (g.range ω h (b i) (x i)).2
    rw [measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,
      uniform01_lt (g.range ω h (b i) (x i)).2]
  have a := Coins.joint_fresh (g.records_meas ω x h b S) (g.records_past ω x h b S) S T mt
  simp_rw [e] at a
  refine Eq.trans ?_ a
  congr 1
  ext u
  apply and_congr_right
  intro r
  refine forall_congr' fun i => forall_congr' fun l => ?_
  have v := (r.2 i l).2
  cases t : d i <;> simp [policy,send,T,t,v]

#print axioms next_attempts
end Adaptive
end
end Aloha.Reference
