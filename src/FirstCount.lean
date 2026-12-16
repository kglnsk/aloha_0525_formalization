import FirstDelivery

/-! At most two sources can use a first delivery on the same triple.
This charges precisely the exceptional terms omitted from the graph. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t j : ℕ} (A : Frame P K t)

def grantAt (j : ℕ) := A.grants.filter (fun q => A.assigned q = j)

variable {A} {q : Role P t}

theorem mem_grant : q ∈ A.grantAt j ↔ A.leftOut q ∧ A.assigned q = j := by
  simp [grantAt,grants]

theorem grant_count (v : A.Valid) (h : FirstDue A.H j t) : (A.grantAt j).card ≤ 2 := by
  obtain ⟨⟨a,b,c,r⟩,y,s⟩ := h
  have n : ((people A.H j).erase y).card = 2 := by
    rw [card_erase_of_mem (person.mpr s.member)]
    change arity A.H j - 1 = 2
    rw [r.arity]
  rw [← n]
  apply card_le_card_of_injOn Role.a
  · intro p g
    obtain ⟨e,z⟩ := mem_grant.mp g
    have d : p.a ≠ y := fun w => e.1.acts.out.1 (w.symm ▸ s.single.hit)
    exact mem_erase.mpr ⟨d,person.mpr (z ▸ (e.first_due v).2)⟩
  intro p g q h e
  exact (mem_grant.mp g).1.1.unique (mem_grant.mp h).1.1 v e

theorem grant_bound (v : A.Valid) (j : ℕ) :
    ∑ q ∈ A.grantAt j, A.value q ≤ if FirstDue A.H j t then gamma else 0 := by
  split
  · next h =>
      have e : ∑ q ∈ A.grantAt j, A.value q ≤ ∑ _q ∈ A.grantAt j, gamma / 2 := by
        apply sum_le_sum
        intro q m
        have g := (mem_grant.mp m).1
        exact (g.1.special_price v (g.special v)).2
      have u : ((A.grantAt j).card : ℝ) ≤ 2 := by exact_mod_cast grant_count v h
      rw [sum_const,nsmul_eq_mul] at e
      linarith only [e,mul_le_mul_of_nonneg_right u gammapos.le]
  next h =>
    have n : A.grantAt j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q m
      obtain ⟨g,e⟩ := mem_grant.mp m
      exact h (e ▸ (g.first_due v).1)
    rw [n,sum_empty]

theorem grant_sum (v : A.Valid) :
    ∑ q ∈ A.grants, A.value q ≤ firstCost A.H t := by
  have z : ∀ q ∈ A.grants, A.assigned q ∈ range t := fun _ h =>
    mem_range.mpr (((mem_filter.mp h).2.first_due v).1.lt)
  rw [← sum_fiberwise_of_maps_to z]
  exact sum_le_sum fun j _ => grant_bound v j

theorem positive_only (A : Frame P K t) :
    A.tape.third t A.wn A.n A.z =
      (∑ p : A.Player, A.value p) + ∑ q ∈ A.grants, A.value q := by
  rw [A.values,grants,sum_filter]
  have e : (∑ p : A.Player, A.value p) =
      ∑ q, if A.vertex q then A.value q else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (fun x => by simp) _).symm
  rw [e,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases g : A.positive q
  · by_cases s : A.eligible q <;> simp [vertex,leftOut,g,s]
  have h : A.value q = 0 := le_antisymm (le_of_not_gt g) (A.nonneg q)
  simp [h]

theorem first_charge (v : A.Valid) :
    A.tape.third t A.wn A.n A.z - firstCost A.H t ≤ ∑ p : A.Player, A.value p := by
  rw [A.positive_only]
  linarith only [grant_sum v]

#print axioms first_charge
end
end Aloha.Frame
