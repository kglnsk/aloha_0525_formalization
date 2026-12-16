import Occurrences
import TriangleCost

/-! A class is specified by the full set of groups missed at a location.
For a set of distinct classes, a configuration with exactly as many
packets as classes must have one packet in each class. -/
namespace Aloha.Poisson
open Geometry Finset Groups
open scoped Classical
noncomputable section

variable {K B : Type} (m : K → B)

def imageSet (x : Multiset K) : Finset B := (x.map m).toFinset

@[simp] theorem image_cons (k : K) (x : Multiset K) :
    imageSet m (k ::ₘ x) = insert (m k) (imageSet m x) := by
  simp [imageSet]

theorem image_cloud {P : Type} (s : Finset P) (loc : P → K) :
    imageSet m (cloud s loc) = s.image (m ∘ loc) := by
  rw [imageSet,cloud,Multiset.map_map,Multiset.toFinset_map]
  simp

theorem image_remainder {x : Multiset K} {F : Finset B} {e : B} (u : e ∉ F)
    (h : imageSet m x = insert e F) (c : x.card = F.card+1) :
    ∃ k y, x = k ::ₘ y ∧ m k = e ∧ imageSet m y = F := by
  have g : e ∈ imageSet m x := by rw [h]; simp
  obtain ⟨k,hk,p⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp g)
  obtain ⟨y,rfl⟩ := Multiset.exists_cons_of_mem hk
  refine ⟨k,y,rfl,p,?_⟩
  rw [image_cons,p] at h
  have q : F ⊆ imageSet m y := by
    intro b hb
    have e' : b ∈ insert e (imageSet m y) := h.symm ▸ mem_insert_of_mem hb
    exact (mem_insert.mp e').resolve_left (by rintro rfl; contradiction)
  have l : (imageSet m y).card ≤ y.card :=
    (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)
  rw [Multiset.card_cons] at c
  exact (eq_of_subset_of_card_le q (by omega)).symm

theorem pick_nn {f : K → Multiset K → ℝ} (h : ∀ k y, 0 ≤ f k y) (x : Multiset K) :
    0 ≤ pick f x := by
  have a := pick_mono (x:=x) (f:=fun _ _ => 0) (g:=f) fun k _ => h k _
  rwa [pick_constant,mul_zero] at a

variable [Fintype K] {w : K → ℝ}

def fibreWeight (w : K → ℝ) (e : B) := len w (univ.filter fun k => m k = e)

theorem fibre_nn (wn : 0 ≤ w) (e : B) : 0 ≤ fibreWeight m w e := len_nn wn _

theorem fibre_sum [Fintype B] (w : K → ℝ) : ∑ e, fibreWeight m w e = size w :=
  sum_fiberwise univ m w

theorem image_product (wn : 0 ≤ w) (F : Finset B) :
    vol w F.card (ind (fun x => imageSet m x = F)) ≤ ∏ e ∈ F, fibreWeight m w e := by
  induction F using Finset.induction_on with
  | empty => simp [vol,ind,imageSet]
  | @insert e F u ih =>
    let g := ind (fun x => imageSet m x = F)
    let f := fun k y => (if m k = e then (1:ℝ) else 0)*g y
    have nonneg : ∀ k y, 0 ≤ f k y := fun k y =>
      mul_nonneg (ind_nn (fun j => m j = e) k) (ind_nn _ y)
    rw [card_insert_of_notMem u,prod_insert u]
    apply (vol_mono (g:=pick f) wn ?_).trans
    · have h : vol w (F.card+1) (pick f) = fibreWeight m w e * vol w F.card g := by
        rw [vol_pick,fibreWeight,len,sum_mul,sum_filter]
        unfold f
        simp only [vol_mul]
        simp [ite_mul,mul_ite]
      exact h.trans_le (mul_le_mul_of_nonneg_left ih (fibre_nn m wn e))
    intro x _ c
    unfold ind
    split
    · rename_i h
      obtain ⟨k,y,rfl,p,z⟩ := image_remainder m u h c
      rw [pick_cons,show f k y = 1 by simp [f,g,ind,p,z]]
      exact le_add_of_nonneg_right (pick_nn (fun i a => nonneg i (k ::ₘ a)) _)
    exact pick_nn nonneg x

#print axioms image_product
end
end Aloha.Poisson
