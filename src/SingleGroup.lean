import MixedWithdrawal

/-! At a singleton success, old partners are precisely all the
one-exterior groups. A second old partner excludes every direct bill
and the exceptional graph allowance. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (m : A.tape.Matches t A.z) (h : Single A.H t u)
  {k : K}
include s m h

theorem single_group (g : k ∈ A.tape.groups t z) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Earlier A.H t u d := by
  obtain ⟨i,r⟩ := Tape.mem_groups.mp g
  have e : 2 ≤ arity A.H i := collision_arity.mp ((m.busy_iff r.1.1.1).mp r.1.1.2)
  rw [s.total,r.2] at e
  have a : A.loc u ∈ A.tape.ask i := by
    rw [s.single h] at e
    change 2 ≤ 1 + Poisson.count _ (A.loc u ::ₘ 0) at e
    by_contra n
    rw [count_one,if_neg n,count_zero] at e
    omega
  have f : Poisson.count (A.tape.ask i) x = 1 := by
    rw [s.single h]
    change Poisson.count _ (A.loc u ::ₘ 0) = _
    rw [count_one,if_pos a,count_zero]
  obtain ⟨d,y,n,p⟩ := s.private_pair r h.hit a f
  exact ⟨d,y,n,i,r.1.1.1,p⟩

theorem old_group (g : Earlier A.H t u d) : A.loc d ∈ A.tape.groups t z := by
  obtain ⟨i,l,p⟩ := g
  exact Tape.mem_groups.mpr
    ⟨i,s.exact_old m l p h.hit (fun v => p.ne ((h d).mp v).symm)⟩

theorem singleton_multiple :
    Multiple A.H t u ↔ 2 ≤ (A.tape.groups t z).card := by
  constructor
  · rintro ⟨a,b,e,f,n⟩
    have d : ¬A.H t a := fun g => by
      obtain ⟨_,_,p⟩ := e
      exact p.ne ((h a).mp g).symm
    exact one_lt_card.mpr ⟨_,s.old_group m h e,_,s.old_group m h f,
      fun i => n (label_unique h.hit d e i)⟩
  intro e
  obtain ⟨a,l,b,r,n⟩ := one_lt_card.mp e
  obtain ⟨d,rfl,_,q⟩ := s.single_group m h l
  obtain ⟨y,rfl,_,g⟩ := s.single_group m h r
  exact ⟨d,y,q,g,fun i => n (congrArg A.loc i)⟩

omit m in
theorem single_width (W : Reference.Word K J I) :
    A.lastAmount W = Shape.survivorRate (len (part A.w A.B) (W.window z).E) := by
  rw [lastAmount,if_pos h.arity,W.width_eq,s.project.1]

end Parts
omit [Fintype K] in
theorem one_charge (h : Single A.H t u) (n : ¬Multiple A.H t u) : A.counterFee = 0 := by
  have g : ¬PaidAt A.H t := fun p => n (p.partners h).1
  rw [counterFee,h.charge,if_neg n,if_neg g,add_zero]

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (h : Single A.H t u)
include s w h

theorem several_single (b : 2 ≤ (A.tape.groups t z).card) :
    A.slotCost W = -eta + if PaidAt A.H t then psi else 0 := by
  have n := (s.singleton_multiple w.2.1 h).mpr b
  rw [single_cost w h,bill_multiple w n (bill_single w h),
    fixed_special_off w h n.notFresh (.inl n),counterFee,h.charge,if_pos n,zero_add,zero_add]

theorem pending_single (b : A.tape.ready t z) : A.slotCost W = -eta := by
  have n : ¬PaidAt A.H t := by
    intro g
    obtain ⟨d,e,y⟩ := (g.partners h).2
    exact w.2.1.pending_iff.mp (b.2.2.2 _ (s.old_group w.2.1 h e)) y
  rw [s.several_single w h b.2.2.1.ge,if_neg n,add_zero]

#print axioms singleton_multiple
#print axioms pending_single
end Parts

end
end Aloha.Frame
