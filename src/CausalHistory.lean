import OnlineCoins
import CanonicalHalfLine

/-! Equality of the actual public feedback word on a causal input
and the word on one finite prefix. It holds pointwise even when
the horizon includes more arrivals than the observed history. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


theorem Policy.feedback_window (q : Policy X) (S : Set X) (k : ℕ) (j : History)
    (x : ℕ → Multiset X) (y : Multiset X)
    (a : ∀ h : History, h.length < j.length+k → q.query h ⊆ S)
    (b : ∀ i, takeSet S (x i) ≤ y) (c : ∃ i, takeSet S (x i) = y) :
    q.feedback j x k = q.feedback j (fun _ => y) k := by
  induction k generalizing j x y with
  | zero => rfl
  | succ k ih =>
    have u (i : ℕ) : takeSet (q.query j) (x i) =
        takeSet (q.query j) (takeSet S (x i)) := by
      rw [take_take,Set.inter_eq_self_of_subset_right (a j (by omega))]
    have v (t : ℕ) : (∀ i, (takeSet (q.query j) (x i)).card ≤ t) ↔
        (takeSet (q.query j) y).card ≤ t := by
      obtain ⟨i,e⟩ := c
      constructor
      · intro l; rw [← e,← u]; exact l i
      intro l k
      rw [u]; exact (Multiset.card_le_card (take_mono _ (b k))).trans l
    have d : (∀ i, (takeSet (q.query j) (x i)).card = 0) ↔
        (takeSet (q.query j) y).card = 0 := by simpa using v 0
    have f (i : ℕ) : takeSet S (takeSet (q.query j)ᶜ (x i)) =
        takeSet (q.query j)ᶜ (takeSet S (x i)) := by
      rw [take_take,take_take,Set.inter_comm]
    have a' (r : Reply) : ∀ h : History, h.length < (r::j).length+k → q.query h ⊆ S :=
      fun h l => a h (by rw [List.length_cons] at l; omega)
    have b' (i : ℕ) : takeSet S (takeSet (q.query j)ᶜ (x i)) ≤ takeSet (q.query j)ᶜ y :=
      (f i).trans_le (take_mono _ (b i))
    have c' : ∃ i, takeSet S (takeSet (q.query j)ᶜ (x i)) = takeSet (q.query j)ᶜ y := by
      obtain ⟨i,e⟩ := c
      exact ⟨i,by rw [f,e]⟩
    simp only [feedback,forall_const,d,v]
    split_ifs
    · exact ih _ _ _ (a' .idle) b' c'
    · exact ih _ _ _ (a' .success) b' c'
    · exact ih _ _ _ (a' .collision) b c

variable {U : Type} [MeasurableSpace U] {ρ : Measure U} {π : Measure Y}
  [IsProbabilityMeasure ρ]

omit [MeasurableSpace Ω] in
theorem HalfLine.causal_history (F : HalfLine ρ π) {p : Ω → Stopped (ℝ × U)}
    {r : ℝ} (l : 0 ≤ r) (a : Causal p r) (ω : Ω) (y : Y) {k n : ℕ} (h : k ≤ n) :
    (p ω).plan.feedback [] (F.source.input y) k =
      (p ω).plan.feedback [] (fun _ => F.packets (r*n) y) k := by
  apply Policy.feedback_window _ (window U (r*n))
  · intro j hj
    have d : (j.length:ℝ)+1 ≤ n := by exact_mod_cast (show j.length+1 ≤ n by simp at hj; omega)
    exact (a ω j).trans (Set.preimage_mono (Set.Icc_subset_Icc_right
      (mul_le_mul_of_nonneg_left d l)))
  · intro i
    rcases le_total (i:ℝ) (r*n) with e|e
    · exact (Multiset.filter_le _ _).trans (F.source.inc y e)
    exact (F.restrict e y).le
  exact ⟨⌈r*n⌉₊,F.restrict (Nat.le_ceil _) y⟩

#print axioms HalfLine.causal_history
end
end Aloha.Reference
