import FaceProduct

/-! The two volume inequalities for exceptional triples. At four
packets the labels matter even when two atom names are identical. -/
namespace Aloha.Poisson
open Geometry Finset Groups Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K G : Type} (m : K → Edge G) {T E : Multiset K → Prop}

theorem two_choices_cloud {P : Type} (S : Finset P) (loc : P → K) (a : ∀ x, T x → Triangle (imageSet m x))
    (q : ∀ x y, T x → E (x+y)) (four : S.card = 4) :
    pick (fun _ => ind T) (cloud S loc) ≤ 2*ind E (cloud S loc) := by
  rw [cloud_pick]
  by_cases p : E (cloud S loc)
  · have u : (∑ i ∈ S, ind T (cloud (S.erase i) loc)) ≤
        ∑ i ∈ S, if Gives S (m ∘ loc) i then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases d : T (cloud (S.erase i) loc)
      · have z := a _ d
        rw [image_cloud] at z
        have g : Gives S (m ∘ loc) i := by
          refine ⟨hi,?_⟩
          convert z using 1
          ext
          simp
        rw [if_pos g]
        simp [ind,d]
      simp only [ind,if_neg d]
      split <;> norm_num
    apply u.trans
    rw [sum_boole,show ind E (cloud S loc) = 1 from if_pos p,mul_one]
    exact_mod_cast atMostTwoDeletions S four (m ∘ loc)
  have g : (∑ i ∈ S, ind T (cloud (S.erase i) loc)) = 0 := by
    refine sum_eq_zero fun i hi => if_neg (fun h => p ?_)
    have e := q _ {loc i} h
    rw [add_comm,Multiset.singleton_add,cloud_cons loc hi] at e
    exact e
  exact g.trans_le (mul_nonneg (by norm_num) (ind_nn E (cloud S loc)))

theorem two_choices (a : ∀ x, T x → Triangle (imageSet m x))
    (q : ∀ x y, T x → E (x+y)) {x : Multiset K} (c : x.card = 4) :
    pick (fun _ => ind T) x ≤ 2*ind E x := by
  obtain ⟨n,loc,rfl⟩ := cloud_exists x
  exact two_choices_cloud m univ loc a q ((cloud_card _ _).symm.trans c)

variable [Fintype K] {w : K → ℝ}

theorem tri_extension (wn : 0 ≤ w) (a : ∀ x, T x → Triangle (imageSet m x))
    (q : ∀ x y, T x → E (x+y)) :
    size w*vol w 3 (ind T) ≤ 2*vol w 4 (ind E) := by
  have t := vol_mono (n:=4) (f:=pick (fun _ => ind T)) (g:=fun x => 2*ind E x)
    wn (fun _ _ c => two_choices m a q c)
  rw [vol_pick,vol_mul,← sum_mul] at t
  exact t

variable [Fintype G]

def triangles (G : Type) [Fintype G] := univ.filter (Triangle (G:=G))

theorem triangle_mem {F : Face G} : F ∈ triangles G ↔ Triangle F := by simp [triangles]

theorem tri_product (wn : 0 ≤ w) (a : ∀ x, T x → Triangle (imageSet m x)) :
    vol w 3 (ind T) ≤ mass (triangles G) (fibreWeight m w) := by
  apply (vol_mono (g:=fun x => ∑ F ∈ triangles G, ind (fun y => imageSet m y = F) x) wn ?_).trans
  · rw [vol_sum]
    refine sum_le_sum fun F h => ?_
    have t := image_product m wn F
    rwa [(triangle_mem.mp h).size] at t
  intro x _ _
  by_cases q : T x
  · have z := triangle_mem.mpr (a x q)
    apply le_trans _ (single_le_sum (f:=fun F => ind (fun y => imageSet m y = F) x)
      (fun _ _ => ind_nn _ _) z)
    simp [ind,q]
  rw [ind,if_neg q]
  exact sum_nonneg (fun _ _ => ind_nn _ _)

theorem tri_total (wn : 0 ≤ w) (a : ∀ x, T x → Triangle (imageSet m x))
    (q : ∀ x y, T x → E (x+y)) {b h G1 : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hm : h ≤ M)
    (price : beta + 3*G1/2 ≤ h*(1+9/20*min (b+size w) 1)) :
    (beta+3*G1/2-h)*vol w 3 (ind T) - h*vol w 4 (ind E) ≤ beta'*b^2/2 :=
  triangleCost (triangles G) (fun _ h => triangle_mem.mp h) univ (fibreWeight m w)
    (fibre_nn m wn) (fun e he => False.elim (he (mem_univ e))) b (size w) h G1 _ _
    hb (size_nn wn) (fibre_sum m w).le (vol_nn wn _ (fun x _ _ => ind_nn _ x))
    (tri_product m wn a) (tri_extension m wn a q) hh hm price

#print axioms tri_total
end
end Aloha.Poisson
