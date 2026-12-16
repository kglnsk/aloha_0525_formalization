import FreshCoordinate
import AdaptiveRandom

/-! Conditional independence of any finite collection of next slot
draws given any event measurable in all previous draws. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


namespace Coins
variable {n : ℕ}

def reset (k : ℕ) (z : (Fin n → Tape) × (Fin n → ℝ)) (i : Fin n) :=
  Function.update (z.1 i) k (z.2 i)

theorem reset_law (k : ℕ) : MeasurePreserving (reset (n:=n) k)
    ((samples coins n).prod (samples uniform01 n)) (samples coins n) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Tape ℝ (Fin n)
  have he : MeasurePreserving e.symm ((samples coins n).prod (samples uniform01 n))
      (samples (coins.prod uniform01) n) :=
    (measurePreserving_arrowProdEquivProdArrow Tape ℝ (Fin n)
      (fun _ => coins) (fun _ => uniform01)).symm
  have a : MeasurePreserving (Canonical.overwrite k) (coins.prod uniform01) coins :=
    Canonical.replace_one (fun _ => uniform01) k
  exact (measurePreserving_pi (fun _ : Fin n => coins.prod uniform01)
    (fun _ => coins) (f := fun _ => Canonical.overwrite k) (fun _ => a)).comp he

def Past (k : ℕ) (E : Set (Fin n → Tape)) :=
  ∀ u v : Fin n → Tape, (∀ i j, j < k → u i j = v i j) → (u ∈ E ↔ v ∈ E)

theorem joint_fresh {k : ℕ} {E : Set (Fin n → Tape)} (m : MeasurableSet E)
    (past : Past k E) (S : Finset (Fin n)) (T : Fin n → Set ℝ)
    (t : ∀ i, MeasurableSet (T i)) :
    samples coins n (E ∩ {u | ∀ i ∈ S, u i k ∈ T i}) =
      samples coins n E * ∏ i ∈ S, uniform01 (T i) := by
  let D := (S : Set (Fin n)).pi T
  have md : MeasurableSet D := MeasurableSet.pi S.countable_toSet (fun i _ => t i)
  have a : Measurable (fun (u : Fin n → Tape) i => u i k) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply k).comp (measurable_pi_apply i)
  have mv : MeasurableSet (E ∩ {u | ∀ i ∈ S, u i k ∈ T i}) := m.inter (a md)
  have e : reset k ⁻¹' (E ∩ {u | ∀ i ∈ S, u i k ∈ T i}) = E ×ˢ D := by
    ext z
    have h := past (reset k z) z.1 (fun _ _ l => Function.update_of_ne l.ne _ _)
    simp only [Set.mem_preimage,Set.mem_inter_iff,h,Set.mem_ofPred,reset,
      Function.update_self,Set.mem_prod,D,Set.mem_pi,Finset.mem_coe]
  rw [← (reset_law k).measure_preimage mv.nullMeasurableSet,e,
    Measure.prod_prod,samples,samples,Measure.pi_pi_finset]

#print axioms joint_fresh
end Coins
end
end Aloha.Reference
