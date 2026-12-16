import PairCount

/-! Uniform bounds for fixed geometry, simultaneously over all
background configurations and all known counts in the log. -/
namespace Aloha.Geometry
open Finset Poisson Pricing
open scoped Classical
noncomputable section

theorem finite_bound {A : Type} [Finite A] (f : A → ℝ) :
    ∃ b, 0 ≤ b ∧ ∀ x, |f x| ≤ b := by
  obtain ⟨b,h⟩ := Finite.bddAbove_range (fun x => |f x|)
  exact ⟨max b 0,le_max_right _ _,fun x => le_max_of_le_left (h ⟨x,rfl⟩)⟩

namespace Log
variable {K : Type} [Fintype K] (P : Log K) (B : Finset K) (i : ℕ)
    {w : K → ℝ} (wn : 0 ≤ w) (n : Profile)

theorem payment_positions (x : Multiset K) (b : Bool) (k z : K)
    (u : (P.band B x i).payment wn n b k z ≠ 0) : k ∈ P.broad x ∧ z ∈ P.support x := by
  let D := P.box i x
  let H := P.band B x i
  have a : D.R ⊆ P.broad x := (P.nested i x).2
  have d : D.S ⊆ P.broad x := D.sub.trans a
  have p : Band.entrance D B b ⊆ P.broad x := by
    cases b
    · exact union_subset (inter_subset_left.trans a)
        (inter_subset_left.trans sdiff_subset)
    exact inter_subset_left.trans a
  have r : H.T ⊆ P.broad x := H.large.trans (sdiff_subset.trans a)
  have f : H.excluded ⊆ P.broad x := sdiff_subset.trans (sdiff_subset.trans a)
  by_contra v
  have omitRow {R S : Finset K} (h : R ⊆ P.broad x) (q : S ⊆ D.S) :
      ¬ (k ∈ R ∧ z ∈ S) := fun c => v ⟨h c.1,q c.2⟩
  apply u
  change H.payment wn n b k z = 0
  rw [Band.payment,Band.row1,Band.row2,Band.row3,Band.row4,onRect,onRect,onRect,onRect,
    if_neg (omitRow p inter_subset_left),if_neg (omitRow f inter_subset_left),
    if_neg (omitRow (inter_subset_left.trans d) sdiff_subset),if_neg (omitRow r sdiff_subset)]
  ring

theorem at_origin (k z : K) (x : Multiset K) (q : P.bill B i wn n k z x ≠ 0) :
    onlyTwo (P.old i) k z x := by
  unfold bill at q
  split at q
  · rename_i o
    have supp : k ∈ P.broad x ∧ z ∈ P.support x := by
      unfold byCount at q
      split_ifs at q
      · exact P.payment_positions B i wn n x false k z q
      · exact P.payment_positions B i wn n x true k z q
      contradiction
    have a := (mem_filter.mp supp.1).2 i o.1 o.2.1
    have b : z ∈ P.old i := of_decide_eq_true ((mem_filter.mp supp.2).2 i o.1 (by rw [o.2.1]; decide))
    have l := o.2.1
    unfold background at l
    exact ⟨a,b,by omega⟩
  contradiction

def loss (w : K → ℝ) :=
  pairs (fun k z y => if P.tracked i k z y then P.debit B i w k z y else 0)

def payment := pairs (P.bill B i wn n)

theorem loss_bound (w : K → ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (P : Log K) (x : Multiset K), |P.loss B i w x| ≤ c := by
  obtain ⟨M,p,h⟩ := finite_bound (fun d : Box K × Bool × K × K =>
    d.1.stepCost w B d.2.1 d.2.2.1 d.2.2.2)
  refine ⟨2*M,by positivity,fun P x => pair_bound (P.old i) p ?_ ?_ x⟩
  · intro k z y
    simp only [debit,Box.decrease,byCount]
    split_ifs
    · exact h (P.box i y,false,k,z)
    · exact h (P.box i y,true,k,z)
    all_goals rw [abs_zero]; exact p
  · intro k z y ne
    split at ne
    · rename_i a
      obtain ⟨e,b,c⟩ := (a.2 i a.1).2.1 rfl
      unfold background at e
      exact ⟨b,c,by omega⟩
    contradiction

theorem payment_bound :
    ∃ c, 0 ≤ c ∧ ∀ (P : Log K) (x : Multiset K), |P.payment B i wn n x| ≤ c := by
  obtain ⟨M,p,h⟩ := finite_bound (fun d : (Σ D : Box K, Band D B) × Bool × K × K =>
    d.1.2.payment wn n d.2.1 d.2.2.1 d.2.2.2)
  refine ⟨2*M,by positivity,fun P x => pair_bound (P.old i) p ?_ (P.at_origin B i wn n) x⟩
  intro k z y
  simp only [bill,byCount]
  split_ifs
  · exact h (⟨P.box i y,P.band B y i⟩,false,k,z)
  · exact h (⟨P.box i y,P.band B y i⟩,true,k,z)
  all_goals rw [abs_zero]; exact p

end Log
end
end Aloha.Geometry
