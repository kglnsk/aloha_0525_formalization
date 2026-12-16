import CoreRoles

/-! Price the first-row orientations and the allocation separately.
If just two members occupy the core, the third is fresh precisely
on the feasible two-point slice. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem joined_le (w : A.Valid) (c : arity A.H t = 3) :
    (∑ d ∈ people A.H t, A.joined d) ≤ A.n.C1 + A.n.G1 := by
  rw [joint_total w,firstAmount,if_pos c]
  have b := w.2.2.2.verified.basic
  have n : (A.jointSet.card : ℝ) ≤ 2 := by exact_mod_cast at_most_two w c
  linarith only [mul_le_mul_of_nonneg_right n (add_nonneg b.C1_nn b.G1_nn)]

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  (c : arity A.H t = 3)
include s w p c

theorem joined_zero (e : Poisson.count (W.window z).core x = 3) :
    (∑ d ∈ people A.H t, A.joined d) = 0 := by
  refine sum_eq_zero fun d _ => Role.per_off _ _ _ ?_
  intro q a _
  obtain ⟨y,h⟩ := triple_extend c a.hits.1 a.hits.2 a.1
  have f := (s.off_core w.2.1 p h).mpr a.root.earlier
  rw [s.core_count (W:=W) h,if_neg f] at e
  split_ifs at e <;> omega

theorem joined_half (e : Poisson.count (W.window z).core x ≠ 2) :
    (∑ d ∈ people A.H t, A.joined d) ≤ (A.n.C1 + A.n.G1)/2 := by
  have a : A.jointSet.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u g v l
    obtain ⟨q,a,rfl⟩ := mem_joint.mp g
    obtain ⟨r,b,rfl⟩ := mem_joint.mp l
    exact by_contra fun neq => e (a.core_size b w c neq s p)
  rw [joint_total w,firstAmount,if_pos c]
  have b := w.2.2.2.verified.basic
  exact mul_le_of_le_one_left (div_nonneg (add_nonneg b.C1_nn b.G1_nn) (by norm_num))
    (by exact_mod_cast a)

theorem allocated_pair (e : Poisson.count (W.window z).core x ≠ 3) :
    allocation A.H A.lengths t = if AnyFresh A.H t then cfree else cold := by
  obtain ⟨_,_,_,h⟩ := of_three c
  obtain ⟨_,_,_,q,g⟩ := s.outside_core (W:=W) h e
  obtain ⟨i,l,a⟩ := (s.off_core w.2.1 p q).mp g
  exact if_pos (show Closed A.H t from ⟨i,l,_,_,q.left,q.mid,a⟩)

theorem feasible_pair (e : Poisson.count (W.window z).core x = 2) :
    AnyFresh A.H t ↔ (W.window z).accepts (x.filter (· ∈ (W.window z).core)) := by
  obtain ⟨_,_,_,h⟩ := of_three c
  obtain ⟨a,b,d,q,g⟩ := s.outside_core (W:=W) h (by omega)
  obtain ⟨l,r⟩ := s.core_two (W:=W) q e g
  have y := (s.off_core w.2.1 p q).mp g
  have m : x.filter (· ∈ (W.window z).core) = A.loc a ::ₘ {A.loc b} := by
    rw [s.triple q]
    rw [show ({A.loc d} : Multiset K) = A.loc d ::ₘ 0 from rfl]
    rw [Multiset.filter_cons_of_pos _ l,Multiset.filter_cons_of_pos _ r,
      Multiset.filter_cons_of_neg _ g,Multiset.filter_zero,Multiset.cons_zero]
  rw [m,← s.triple_fresh w.2.1 p q.cycle.cycle]
  refine ⟨?_,fun f => ⟨d,q.right,f⟩⟩
  rintro ⟨i,u,v⟩
  rcases (q.mem i).mp u with rfl|rfl|rfl
  · exact False.elim (v.earlier y)
  · exact False.elim (v.earlier y.flip)
  exact v

#print axioms feasible_pair
#print axioms joined_half
end Parts

end
end Aloha.Frame
