import CrossIndex

/-! Length inequalities for each of the two groups. A realized
positive-weight source belongs to its common outside support, so
the inverse length is positive on the terms that require division. -/
namespace Aloha.Geometry
open Finset Poisson
open scoped Classical
noncomputable section

variable {K : Type} {w : K → ℝ}

theorem len_union_le (wn : 0 ≤ w) (S T : Finset K) :
    len w (S ∪ T) ≤ len w S + len w T :=
  (le_add_of_nonneg_right (len_nn wn (S ∩ T))).trans_eq sum_union_inter

theorem len_pos_of {k : K} {S : Finset K} (wn : 0 ≤ w) (m : k ∈ S) (n : w k ≠ 0) :
    0 < len w S := (lt_of_le_of_ne (wn k) n.symm).trans_le
  (single_le_sum (f:=w) (fun u _ => wn u) m)

end
end Aloha.Geometry
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

theorem width_outer (A : Frame P K t) (q : A.Player) :
    (A.geo q).w = len (part A.w (A.tape.U t)) (A.tape.outer t (A.rest q) ∩ A.B) := by
  have E : (A.box q).R ∩ A.B ∪ (A.box q).E ∩ A.B = A.tape.outer t (A.rest q) ∩ A.B := by
    have g : (A.box q).R ⊆ A.tape.outer t (A.rest q) := A.tape.rect_sub
    ext k
    simp only [box,A.tape.rect_E,mem_union,mem_inter,mem_sdiff]
    have w : k ∈ (A.box q).R → k ∈ A.tape.outer t (A.rest q) := fun h => g h
    unfold box at w
    tauto
  rw [← E,len_union _ ((A.box q).disj.symm.mono inter_subset_left inter_subset_left)]
  rfl

theorem point_live (q : A.Player) (g : lives A.w A.z) : A.w (A.point q) ≠ 0 :=
  g _ (cloud_mem.mpr ⟨A.src q,mem_univ _,rfl⟩)

namespace apart
variable (e : A.apart q r) (v : A.Valid)
include e v

theorem inside_lengths :
    (A.geo q).u ≤ len A.w (A.inner q r) ∧ len A.w (A.inner q r) ≤ (A.geo q).w := by
  have h := A.tape.subset v.1
  constructor
  · change len (part A.w (A.tape.U t)) ((A.box q).S ∩ A.B) ≤ _
    rw [len_part_of A.w (show (A.box q).S ∩ A.B ⊆ A.tape.U t from inter_subset_right.trans h)]
    exact len_le A.wn (e.inner_lower v)
  rw [width_outer,len_part_of A.w (show A.tape.outer t (A.rest q) ∩ A.B ⊆ A.tape.U t from
    inter_subset_right.trans h)]
  exact len_le A.wn (e.inner_upper v)

theorem outside_length : len A.w (A.outer q r) ≤ (A.geo q).R + (A.geo q).l := by
  have g := len_le A.wn (e.outer_upper v)
  refine g.trans ((len_union_le A.wn _ _).trans_eq ?_)
  rw [← len_part,← len_part]
  rfl

theorem outer_pos (g : lives A.w A.z) : 0 < len A.w (A.outer q r) :=
  len_pos_of A.wn (e.point_outside v) (point_live q g)

theorem share_le (g : lives A.w A.z) :
    (A.geo q).s ≤ len A.w (A.inner q r) / len A.w (A.outer q r) := by
  exact (div_le_div_of_nonneg_right (e.inside_lengths v).1 ((e.outer_pos v g).le.trans (e.outside_length v))).trans
    (div_le_div_of_nonneg_left (len_nn A.wn _) (e.outer_pos v g) (e.outside_length v))

#print axioms inside_lengths
#print axioms share_le
end apart
end
end Aloha.Frame
