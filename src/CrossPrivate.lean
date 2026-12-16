import CrossTriple

/-! A private requirement for each inserted point and the exact
triangle of missed groups if all background choices contribute. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {j : K}

theorem busy_private (h : Poisson.count (D.ask t) z = 0) (s : j ∈ D.ask t)
    (v : D.crossPair t w n k l (j ::ₘ z) ≠ 0) : ∃ d, D.privateTo t z k l j d := by
  have r := (pair_support v).1
  obtain ⟨⟨d,e⟩,_,p⟩ := r.order
  rw [busy_rect (by rw [count_one,h,if_pos s]) r p] at v
  rcases Bridge.rect_support v with ⟨a,b⟩|⟨a,b⟩ <;> exact ⟨_,wing_private s a b⟩

theorem private_distinct (s : j ∈ D.ask t) (v : D.crossPair t w n k l (j ::ₘ z) ≠ 0)
    (u : D.privateTo t z k l j d) (r : D.privateTo t z l k j e) : d ≠ e := by
  rintro rfl
  obtain ⟨i,a,_,m,g⟩ := u
  obtain ⟨f,b,_,q,p⟩ := r
  have y := (shortOf_add s).mpr ⟨a,g⟩
  have x := (shortOf_add s).mpr ⟨b,p⟩
  rcases (pair_support v).2.2.2 d (mem_groups.mpr ⟨_,y⟩) with z|z
  · exact q ((mem_inside.mp z).2 _ x)
  exact m ((mem_inside.mp z).2 _ y)

theorem missingTwo.edge (c : D.missingTwo t z k) (p : d ∈ D.missed t z k)
    (q : e ∈ D.missed t z k) (u : d ≠ e) : D.missed t z k = {d,e} :=
  (eq_of_subset_of_card_le (show ({d,e} : Finset K) ⊆ D.missed t z k by
    simp [insert_subset_iff,p,q]) (by simp [c.2.1,u])).symm

theorem all_choices (h : Poisson.count (D.ask t) z = 0)
    (a : k ∈ D.ask t) (b : l ∈ D.ask t) (s : j ∈ D.ask t)
    (u : D.crossPair t w n k l (j ::ₘ z) ≠ 0)
    (v : D.crossPair t w n k j (l ::ₘ z) ≠ 0)
    (r : D.crossPair t w n l j (k ::ₘ z) ≠ 0) :
    Groups.Triangle (imageSet (D.missed t z) (k ::ₘ l ::ₘ {j})) := by
  obtain ⟨x,px⟩ := busy_private h s u
  obtain ⟨y,py⟩ := busy_private h a r
  have vs := v
  rw [crossPair_swap] at vs
  obtain ⟨o,po⟩ := busy_private h b vs
  have xy := private_distinct s u px py.swap
  have xo := private_distinct b v px.swap po
  have yo := private_distinct a r py po.swap
  have e1 := ((pair_support r).1.missing a).edge (po.missed a) (py.swap.missed a) yo.symm
  have e2 := ((pair_support v).1.missing b).edge (po.swap.missed b) (px.missed b) xo.symm
  have e3 := ((pair_support u).1.missing s).edge (py.missed s) (px.swap.missed s) xy.symm
  refine ⟨o,y,x,yo.symm,xo.symm,xy.symm,?_⟩
  simp only [image_cons,e1,e2]
  simp [imageSet,e3]
  ext g; simp

theorem all_choices_of_gt (b : Basic n) (h : Poisson.count (D.ask t) z = 0)
    (i : k ∈ D.ask t) (g : l ∈ D.ask t) (s : j ∈ D.ask t)
    (v : n.G1 < D.crossBill t w n (k ::ₘ l ::ₘ j ::ₘ z)) :
    Groups.Triangle (imageSet (D.missed t z) (k ::ₘ l ::ₘ {j})) := by
  rw [triple_cross h i g s] at v
  apply all_choices (w:=w) (n:=n) h i g s
  all_goals
    intro e
    rw [e] at v
    linarith only [v,busy_le b h s w k l,busy_le b h g w k j,busy_le b h i w l j]

#print axioms private_distinct
#print axioms all_choices_of_gt

end
end Aloha.Tape
