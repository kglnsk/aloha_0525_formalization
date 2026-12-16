import Directions

/-! If the assignment ledger needs the reduced price, there really
is a second graph witness sharing the other two vertices. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}

def present (A : Frame P K t) (u : P) := ∃ q : A.Player, A.src q = u

namespace Arrow
variable (g : A.Arrow)

def opposite := ∃ j, Exchange.Witness (Base A.H t g.source g.z g.target g.y)
  (Col A.H g.z) (Col A.H g.source) j

def reduced := A.present g.y ∧ A.present g.z ∧ g.opposite

theorem alternate (a : A.Valid) (d : A.present g.z) (e : g.opposite) :
    ∃ j : Fin t, Time.Triple A.H j g.z g.target g.y ∧
      ∀ i, i < t → ¬ Internal A.H j i := by
  obtain ⟨j,⟨lt,m⟩,z,p⟩ := e
  change A.H j g.z at z
  change ¬ A.H j g.source at p
  have f := (g.old a).noMate (g.p.property.1.live a)
  change ¬ A.H g.slot g.z at f
  have old := (g.old a).tr
  have r : g.z ≠ g.target := fun b => f (b.symm ▸ old.mid)
  have u : g.z ≠ g.y := fun b => f (b.symm ▸ old.right)
  have tr : Time.Triple A.H j g.z g.target g.y := by
    refine ⟨r,u,old.bc,?_⟩
    intro w
    have := m w
    grind
  refine ⟨⟨j,lt⟩,tr,?_⟩
  obtain ⟨q,h⟩ := d
  have l := q.property.1.live a
  change Live A.H t (A.org q) (A.src q) (A.mate q) at l
  rw [h] at l
  have m' : A.mate q = g.source := l.only g.p.val.i.isLt (g.p.property.1.live a).start.1.flip
  have outside : ∀ w, A.H j w → ¬ A.H g.slot w → w = g.z := by
    intro w k n
    rcases (tr.mem _).mp k with v|v|v
    · exact v
    · exact False.elim (n (v.symm ▸ old.mid))
    exact False.elim (n (v.symm ▸ old.right))
  rintro i l' ⟨x,y,hx,hy,b⟩
  change A.H j x at hx
  change A.H j y at hy
  by_cases k : A.H g.slot x
  · by_cases s : A.H g.slot y
    · exact (g.old a).intact l' ⟨_,_,k,s,b⟩
    have q' : Time.Pair A.H i g.z x := outside y hy s ▸ b.flip
    have n : x = g.source := (l.only l' q').symm.trans m'
    exact p (n ▸ hx)
  have q' : Time.Pair A.H i g.z y := outside x hx k ▸ b
  have n : y = g.source := (l.only l' q').symm.trans m'
  exact p (n ▸ hy)

theorem ratio_full (a : A.Valid) (c : g.reduced) :
    ratio A.edges g.h g.p = 3/2 := by
  obtain ⟨⟨y,e⟩,z,h⟩ := c
  obtain ⟨i,tr,u⟩ := g.alternate a z h
  obtain ⟨z',f⟩ := z
  rw [← f,← e] at tr
  obtain ⟨w,zq,xq,yq⟩ := latest_witness (q:=z') (r:=g.x) tr u
  have no : ¬A.H g.slot (A.src z') := by
    rw [f]
    exact (g.old a).noMate (g.p.property.1.live a)
  have neq : w ≠ g.h := fun b => no (edge_iff.mp (b ▸ zq))
  have gtr := g.triple a
  have ym : y ∈ A.edges g.h := edge_iff.mpr (by rw [e]; exact gtr.left)
  have yp : y ≠ g.p := fun b => gtr.ab (e.symm.trans (congrArg A.src b))
  have yx : y ≠ g.x := fun b => gtr.ac (e.symm.trans (congrArg A.src b))
  have r : (A.edges g.h).card = 3 := by
    have n := two_lt_card.mpr ⟨y,ym,g.p,g.left,g.x,g.mem,yp,yx,g.different⟩
    have := sizes a g.h
    omega
  apply if_pos
  refine ⟨r,w,neq,?_⟩
  intro b m
  have e' : b ≠ g.p ∧ b ∈ A.edges g.h :=
    (@mem_erase _ (fun x y => Classical.propDecidable (x = y)) _ _ _).mp m
  have n := e'.1
  have v := edge_iff.mp e'.2
  rcases (gtr.mem (A.src b)).mp v with d|d|d
  · exact edge_iff.mpr (by rw [d,← e]; exact yq)
  · exact False.elim (n (source_inj a d))
  exact edge_iff.mpr (by rw [d]; exact edge_iff.mp xq)

def units := if Fresh A.H (A.org g.p) g.z then
    (if g.reduced then 200 else 300) else (if g.reduced then 154 else 231)

theorem factor_le (a : A.Valid) : g.factor ≤ amount g.units := by
  unfold factor
  by_cases h : g.reduced
  · rw [g.ratio_full a h]
    unfold units rev z
    by_cases q : Fresh A.H (A.org g.p) (A.mate g.p) <;>
      norm_num [q,h,Pricing.f,Numeric.factor,Numeric.phi,amount,J,xi,delta]
  have l := (ratio_le A.edges g.h g.p).1
  have n : 0 ≤ Pricing.f (A.rev g.p) * J := by
    cases A.rev g.p <;> norm_num [Pricing.f,Numeric.factor,Numeric.phi,J,xi,delta]
  refine (div_le_self n l).trans ?_
  unfold units rev z
  by_cases q : Fresh A.H (A.org g.p) (A.mate g.p) <;>
    norm_num [q,h,Pricing.f,Numeric.factor,Numeric.phi,amount,J,xi,delta]

#print axioms factor_le
end Arrow
end
end Aloha.Frame
