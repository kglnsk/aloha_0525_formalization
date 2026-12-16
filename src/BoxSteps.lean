import ChronologicalBox

/-! Exact next rectangles and prices, including the additional set
of positions lost only after a third packet entered the query. -/
namespace Aloha
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

namespace Geometry
variable {K : Type}

theorem len_part (w : K → ℝ) (A S : Finset K) :
    len (part w A) S = len w (S ∩ A) := by
  rw [show S ∩ A = S.filter (· ∈ A) by ext; simp]
  simp [len,part,sum_filter]

theorem len_clear (w : K → ℝ) (A S B : Finset K) :
    len (part w (A \ B)) S = len (part w A) (S \ B) := by
  rw [len_part,len_part]
  congr 1
  ext
  simp only [mem_sdiff,mem_inter]
  tauto

theorem Box.price_clear (F : Box K) (w : K → ℝ) (A B : Finset K) :
    F.price (part w (A \ B)) = (F.outside B).price (part w A) := by
  simp only [price,outside,len_clear]

end Geometry
namespace Tape
variable {K : Type} [Fintype K] (D : Tape K) {i t : ℕ} {k l : K} {x : Multiset K}

theorem unchanged (u : i < t) (h : ¬ D.busy t ∨ 2 ≤ Poisson.count (D.ask t) x) :
    D.rect (t+1) i x = D.rect t i x := by
  have a : (D.rect (t+1) i x).R = (D.rect t i x).R := by
    ext k
    rw [D.R_next u]
    exact and_iff_left_of_imp fun _ p e => False.elim (by have := h.resolve_left (not_not.mpr p); omega)
  have b : D.outer (t+1) x = D.outer t x := by
    ext k
    rw [D.outer_next]
    exact and_iff_left_of_imp fun _ p e => False.elim (by have := h.resolve_left (not_not.mpr p); omega)
  refine Box.sets ?_ a ?_
  · ext k
    rw [D.S_next]
    exact and_iff_left_of_imp fun _ p e => False.elim (by have := h.resolve_left (not_not.mpr p); omega)
  rw [rect_E,rect_E,a,b]

theorem repeat_step (u : i < t) (q : D.busy t) (e : Poisson.count (D.ask t) x = 0) :
    D.rect (t+1) i x = (D.rect t i x).inside (D.ask t) false := by
  have a : (D.rect (t+1) i x).R = (D.rect t i x).R ∩ D.ask t := by
    ext k
    rw [D.R_next u]
    simp [q,e]
  have b : D.outer (t+1) x = D.outer t x ∩ D.ask t := by
    ext k
    rw [D.outer_next]
    simp [q,e]
  refine Box.sets ?_ a ?_
  · ext k
    rw [D.S_next]
    simp [Box.inside,q,e]
  rw [rect_E,a,b]
  change _ = (D.rect t i x).E ∩ D.ask t
  rw [rect_E]
  ext
  simp only [mem_inter,mem_sdiff]
  tauto

theorem triple_step (u : i < t) (q : D.busy t) (e : Poisson.count (D.ask t) x = 1) :
    D.rect (t+1) i x = (D.rect t i x).inside (D.ask t) true := by
  have a : (D.rect (t+1) i x).R = (D.rect t i x).R ∩ D.ask t := by
    ext k
    rw [D.R_next u]
    simp [q,e]
  have b : D.outer (t+1) x = D.outer t x := by
    ext k
    rw [D.outer_next]
    simp [e]
  refine Box.sets ?_ a ?_
  · ext k
    rw [D.S_next]
    simp [Box.inside,q,e]
  rw [rect_E,a,b]
  change _ = (D.rect t i x).E ∪ ((D.rect t i x).R \ D.ask t)
  rw [rect_E]
  ext k
  have g : k ∈ (D.rect t i x).R → k ∈ D.outer t x := fun v => D.rect_sub v
  simp only [mem_inter,mem_sdiff,mem_union]
  tauto

theorem rest_count (h : D.Clean (t+1)) (x : Multiset K) :
    Poisson.count (D.ask t) (D.restOf t x) = Poisson.count (D.ask t) x := by
  rw [restOf,Reference.Word.after,Poisson.count,Poisson.count,Multiset.filter_filter]
  exact congrArg Multiset.card (Multiset.filter_congr (fun k _ =>
    ⟨fun p => p.1,fun p => ⟨p,D.subset h p⟩⟩))

theorem loss_formula (h : D.Clean (t+1)) (w : K → ℝ) (k l : K) (x : Multiset K) :
    D.orderLoss t i w k l x =
      (D.rect t i x).decrease (part w (D.U t)) (D.ask t) (Poisson.count (D.ask t) x) k l := by
  rw [orderLoss,Log.debit,D.rest_count h]
  rfl

#print axioms triple_step
end Tape
end
end Aloha
