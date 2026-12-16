import LevelCosts

/-! Give packets distinct labels without requiring distinct locations.
Erasure of a label removes just one occurrence of the corresponding atom. -/
namespace Aloha.Poisson
open Geometry Finset
open scoped Classical
noncomputable section

variable {K P : Type}

def cloud (S : Finset P) (loc : P → K) := S.val.map loc

@[simp] theorem cloud_card (S : Finset P) (loc : P → K) :
    (cloud S loc).card = S.card := Multiset.card_map _ _

@[simp] theorem cloud_empty (loc : P → K) : cloud ∅ loc = 0 := by simp [cloud]

theorem cloud_mem {S : Finset P} {loc : P → K} {k : K} :
    k ∈ cloud S loc ↔ ∃ p ∈ S, loc p = k := Multiset.mem_map

theorem cloud_erase {S : Finset P} (loc : P → K) {i : P} (u : i ∈ S) :
    cloud (S.erase i) loc = (cloud S loc).erase (loc i) := by
  rw [cloud,erase_val,cloud]
  exact Multiset.map_erase_of_mem _ _ u

theorem cloud_cons {S : Finset P} (loc : P → K) {i : P} (u : i ∈ S) :
    loc i ::ₘ cloud (S.erase i) loc = cloud S loc := by
  rw [cloud_erase loc u,Multiset.cons_erase (cloud_mem.mpr ⟨i,u,rfl⟩)]

theorem cloud_filter (S : Finset P) (loc : P → K) (A : K → Prop) [DecidablePred A] :
    (cloud S loc).filter A = cloud (S.filter (fun i => A (loc i))) loc := by
  rw [cloud,Multiset.filter_map]
  rfl

theorem cloud_count (S : Finset P) (loc : P → K) (A : Finset K) :
    count A (cloud S loc) = (S.filter (fun i => loc i ∈ A)).card := by
  rw [count,cloud_filter,cloud_card]

theorem cloud_exists (x : Multiset K) : ∃ n : ℕ, ∃ loc : Fin n → K, cloud univ loc = x := by
  refine ⟨x.toList.length,x.toList.get,?_⟩
  rw [cloud,Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]

theorem cloud_pick (S : Finset P) (loc : P → K) (f : K → Multiset K → ℝ) :
    pick f (cloud S loc) = ∑ i ∈ S, f (loc i) (cloud (S.erase i) loc) := by
  rw [pick,show (cloud S loc).map (fun k => f k ((cloud S loc).erase k)) =
    S.val.map (fun i => f (loc i) ((cloud S loc).erase (loc i))) from Multiset.map_map _ _ _,
    ← sum_eq_multiset_sum]
  exact sum_congr rfl fun i hi => by rw [cloud_erase loc hi]

theorem cloud_pairs (S : Finset P) (loc : P → K) (f : K → K → Multiset K → ℝ) :
    pairs f (cloud S loc) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, f (loc i) (loc j) (cloud ((S.erase i).erase j) loc) := by
  simp only [pairs,cloud_pick]

#print axioms cloud_pairs
end
end Aloha.Poisson
