import GraphCase

/-! Each ordered incidence carries the indices of its witness,
source and target. The two outside participants are recovered before
choosing the location of the inserted point. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ}

@[ext] structure Arrow (A : Frame P K t) where
  h : A.Witness
  p : A.Player
  x : A.Player
  left : p ∈ A.edges h
  right : x ∈ (A.edges h).erase p

namespace Arrow
variable {A : Frame P K t}

def equiv : A.Arrow ≃ Σ h : A.Witness, Σ p : ↥(A.edges h), ↥((A.edges h).erase p.val) where
  toFun := fun g => ⟨g.h,⟨g.p,g.left⟩,⟨g.x,g.right⟩⟩
  invFun := fun g => ⟨g.1,g.2.1.val,g.2.2.val,g.2.1.property,g.2.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype A.Arrow := Fintype.ofEquiv _ equiv.symm

variable (g : A.Arrow)

theorem mem : g.x ∈ A.edges g.h := (mem_erase.mp g.right).2
theorem different : g.p ≠ g.x := (mem_erase.mp g.right).1.symm

abbrev source := A.src g.p
abbrev target := A.src g.x
abbrev z := A.mate g.p
abbrev v := A.mate g.x
abbrev slot := g.h.val.val

def y : P :=
  if e : ∃ y, Time.Triple A.H g.slot y g.source g.target then e.choose else g.source

theorem distinct (a : A.Valid) : g.source ≠ g.target :=
  fun e => g.different (source_inj a e)

theorem triple (a : A.Valid) : Time.Triple A.H g.slot g.y g.source g.target := by
  have e := Time.Triple.thirdExists g.h.property.1 (edge_iff.mp g.left)
    (edge_iff.mp g.mem) (g.distinct a)
  rw [y,dif_pos e]
  exact e.choose_spec

theorem old (a : A.Valid) : OldWitness A.H t g.slot g.source g.target g.y :=
  witness_old (h:=g.h) (q:=g.p) (r:=g.x) (g.triple a)

theorem outside (a : A.Valid) :
    ¬A.H t g.source ∧ ¬A.H t g.z ∧ ¬A.H t g.target ∧ ¬A.H t g.v ∧ ¬A.H t g.y := by
  have p := g.p.property.1
  have x := g.x.property.1
  have c : ¬Collision A.H t := fun k => by
    have := collision_arity.mp k
    have := p.small
    omega
  exact ⟨p.acts.out.1,p.acts.out.2,x.acts.out.1,x.acts.out.2,
    (g.old a).outside (p.live a) c (p.allowed a g.p.property.2)⟩

def factor := Pricing.f (A.rev g.p) * J / ratio A.edges g.h g.p
def denom := (A.geo g.p).R + (A.geo g.p).l
def cost := fee (A.rev g.p) (A.geo g.p) / ratio A.edges g.h g.p

theorem factor_nn : 0 ≤ g.factor := by
  apply div_nonneg _ (ratio_pos _ _ _).le
  exact mul_nonneg (by cases A.rev g.p <;> norm_num [Pricing.f,Numeric.factor,Numeric.phi])
    (by norm_num [J,xi,delta])

theorem denom_pos : 0 < g.denom :=
  add_pos_of_pos_of_nonneg ((A.geo g.p).ht.trans_le (A.geo g.p).rt) (A.geo g.p).hl

theorem cost_eq : g.cost = (A.geo g.p).u * (g.factor/g.denom) := by
  unfold cost fee Pricing.Geometry.s Shape.share factor denom
  ring

theorem cost_nn : 0 ≤ g.cost := by
  rw [g.cost_eq]
  exact mul_nonneg (A.geo g.p).hu (div_nonneg g.factor_nn g.denom_pos.le)

end Arrow

theorem sum_arrows (A : Frame P K t) : (∑ g : A.Arrow, g.cost) = A.charges := by
  rw [← Fintype.sum_equiv Arrow.equiv.symm (fun g => (Arrow.equiv.symm g).cost)
    Arrow.cost (fun _ => rfl)]
  simp_rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← sum_coe_sort (A.edges i)]
  apply sum_congr rfl
  intro p _
  simp only [Arrow.cost,Arrow.equiv,Equiv.coe_fn_symm_mk,sum_const,card_univ,Fintype.card_coe]
  congr 2
  ext
  simp

#print axioms Arrow.old
#print axioms sum_arrows
end
end Aloha.Frame
