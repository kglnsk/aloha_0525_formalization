import OnlineAloha
import RealizedCoins

/-! The arrival gate enforces exact causality on every sample,
and leaves the prescribed coin law unchanged for packets that
have arrived. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


theorem coins_nonnegative : ∀ᵐ u ∂coins, ∀ k, 0 ≤ u k := by
  apply ae_all_iff.mpr; intro k
  rw [ae_iff]
  simpa only [not_le, ENNReal.ofReal_zero] using coin_lt k (zero_le_one' ℝ)

theorem sample_nonnegative (n : ℕ) :
    ∀ᵐ u ∂samples coins n, ∀ i k, 0 ≤ u i k := by
  apply ae_all_iff.mpr; intro i
  exact (measurePreserving_eval (fun _ : Fin n => coins) i).quasiMeasurePreserving.ae
    coins_nonnegative

namespace Adaptive
variable {n : ℕ} (g : Adaptive Ω ℝ) (r : ℝ) (ω : Ω) (x : Fin n → ℝ)
    (h : History) (b : Fin n → List Bool) (S : Finset (Fin n))

def onlineRecords : Set (Fin n → Tape) := {u |
  (g.onlinePolicy r ω).feedback [] (fun _ => tagged x u) h.length = h ∧
  ∀ i ∈ S, (x i,u i) ∈ (g.onlinePolicy r ω).uncovered h ∧
    (g.gated r).localHist ω (x i) (u i) h = b i}

theorem queries_agree {u : Tape} (a : ∀ k, 0 ≤ u k) (v : ℝ) :
    (v,u) ∈ (g.onlinePolicy r ω).query h ↔ (v,u) ∈ ((g.gated r).policy ω).query h := by
  by_cases z : v ∈ ready r h
  · exact and_iff_right z
  simp [onlinePolicy,policy,send,gated,z,not_lt.mpr (a h.length)]

theorem records_agree :
    g.onlineRecords r ω x h b S =ᵐ[samples coins n] (g.gated r).records ω x h b S := by
  filter_upwards [sample_nonnegative n] with u hu
  let l := fun i => (x i,u i)
  have f := (g.onlinePolicy r ω).feedback_dep ((g.gated r).policy ω) l l h.length [] univ
    (fun j _ i => g.queries_agree r ω j (hu i) _)
  have w (i : Fin n) := (g.onlinePolicy r ω).uncovered_dep ((g.gated r).policy ω)
    (x i,u i) (x i,u i) h (fun j _ => g.queries_agree r ω j (hu i) _)
  apply propext
  change _ ∈ g.onlineRecords r ω x h b S ↔ _ ∈ (g.gated r).records ω x h b S
  unfold l at f
  simp only [onlineRecords,records,Set.mem_ofPred,tagged,f,w]

theorem online_attempts (a : ∀ i ∈ S, x i ∈ ready r h) (d : Fin n → Bool) :
    samples coins n (g.onlineRecords r ω x h b S ∩
      {u | ∀ i ∈ S, ((x i,u i) ∈ (g.onlinePolicy r ω).query h ↔ d i = true)}) =
      samples coins n (g.onlineRecords r ω x h b S) *
        ∏ i ∈ S, (if d i then ENNReal.ofReal (g.prob ω h (b i) (x i))
          else 1 - ENNReal.ofReal (g.prob ω h (b i) (x i))) := by
  have t := g.records_agree r ω x h b S
  refine Eq.trans ?_ (Eq.trans ((g.gated r).next_attempts ω x h b S d) ?_)
  · apply measure_congr
    filter_upwards [t, sample_nonnegative n] with u v hu
    apply propext
    change (g.onlineRecords r ω x h b S u ∧ _) ↔ ((g.gated r).records ω x h b S u ∧ _)
    rw [v]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ =>
      iff_congr (g.queries_agree r ω h (hu i) _) Iff.rfl
  · rw [measure_congr t]
    apply congrArg (_ * ·)
    exact prod_congr rfl fun i hi => by simp [gated,a i hi]

#print axioms online_attempts
end Adaptive
end
end Aloha.Reference
