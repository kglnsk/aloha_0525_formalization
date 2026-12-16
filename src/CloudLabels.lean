import WordExchange

/-! Two labellings of the same population admit a location-preserving
bijection. Its restrictions are used when deleting one or two points. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K P Q : Type} {S : Finset P} {loc : P → K} {pos : Q → K}

theorem cloud_subtype (S : Finset P) (loc : P → K) :
    cloud univ (fun i : ↥S => loc i) = cloud S loc := by
  change (S.attach.val.map (loc ∘ Subtype.val)) = S.val.map loc
  rw [← Multiset.map_map,attach_val,Multiset.attach_map_val]

variable [Fintype P] [Fintype Q]

theorem same_labels (h : cloud univ loc = cloud univ pos) :
    ∃ e : Q ≃ P, ∀ q, loc (e q) = pos q := by
  have b (k : K) : Fintype.card {q // pos q = k} = Fintype.card {p // loc p = k} := by
    have eq := congrArg (count {k}) h.symm
    rw [cloud_count,cloud_count] at eq
    simpa [Fintype.card_subtype] using eq
  let E := fun k => Fintype.equivOfCardEq (b k)
  refine ⟨(Equiv.sigmaFiberEquiv pos).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv loc)),fun q => ?_⟩
  exact (E (pos q) ⟨q,rfl⟩).property

omit [Fintype P] in
theorem part_labels (h : cloud S loc = cloud univ pos) :
    ∃ f : Q → P, Function.Injective f ∧ (∀ q, loc (f q) = pos q) ∧
      ∀ p, (∃ q, f q = p) ↔ p ∈ S := by
  obtain ⟨e,g⟩ := same_labels ((cloud_subtype S loc).trans h)
  refine ⟨fun q => (e q).val,Subtype.val_injective.comp e.injective,g,fun p => ?_⟩
  constructor
  · rintro ⟨q,rfl⟩
    exact (e q).property
  intro m
  exact ⟨e.symm ⟨p,m⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

#print axioms part_labels
end
end Aloha.Poisson
