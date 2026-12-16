import ReserveTrace

/-! A positive bonus forces an old third participant. If the current
partner is free in the reduced history, each such participant requires
a distinct closing. -/
namespace Aloha.Time
open Finset Poisson Price
open scoped Classical
noncomputable section

variable {P Q : Type} {v : P} {x y d r : Q}
  {H : History P} {G : History Q} {t i k : ℕ}

namespace Erasure
variable {R : Erasure H G v}
  (o : Offer H k t (R.up x) (R.up y) v (R.up d))
  (b : Boost H k t (R.up x) (R.up y) v)

include o b in
theorem unique_partner (n : ¬Earlier G t x y) (e : Earlier G t x r) : r = d := by
  obtain ⟨i,l,p⟩ := e
  have tr := (R.restore_triple p (R.must_hit o.first.2 l p)).cycle.swap
  by_cases a : i = k
  · subst i
    exact R.inj (tr.first o.tr)
  have f := R.inj (b.2 l a tr)
  exact False.elim (n ⟨i,l,f ▸ p⟩)

include o b in
theorem one_partner (n : ¬Earlier G t x y) : ¬Multiple G t x := by
  rintro ⟨a,c,g,h,f⟩
  exact f ((unique_partner o b n g).trans (unique_partner o b n h).symm)

include o b in
theorem partner_close {a : P} (f : Fresh G t y)
    (p : Prior H t (R.up x) (R.up y) (R.up d) a) :
    ∃ r, R.up r = a ∧ d ≠ r ∧ ∃ i, Closes G i t ∧ Triple G i r x y := by
  obtain ⟨⟨j,l,w⟩,i,it,h⟩ := p
  have n : a ≠ v := fun e => o.owner l (e ▸ w.flip)
  obtain ⟨r,rfl⟩ := R.lift a n
  have u := R.keep_triple h
  have q : d ≠ r := (R.keep_pair w).ne
  refine ⟨r,rfl,q,i,u.closing it (R.keep_pair o.first.1) f ?_,u⟩
  intro e
  exact q (unique_partner o b (fun m => f.earlier m.flip) e).symm

include o b in
theorem enhanced {a : P} (p : Prior H t (R.up x) (R.up y) (R.up d) a) :
    Enhanced G t x := by
  obtain ⟨m,l,n,_⟩ := R.trace o
  refine ⟨y,m,one_partner o b,?_⟩
  intro f
  obtain ⟨r,_,e,h⟩ := partner_close o b f p
  exact ⟨d,r,⟨k,o.lt,l⟩,n,e,h⟩

variable [Fintype P]
include o b in
theorem single_bonus (f : Fresh G t y) (c : (closings G t).card ≤ 1) :
    bonus (partners H t (R.up x) (R.up y) (R.up d)).card ≤ J := by
  have e : (partners H t (R.up x) (R.up y) (R.up d)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha z hz
    obtain ⟨r,rfl,_,i,li,u⟩ := partner_close o b f (mem_filter.mp ha).2
    obtain ⟨s,rfl,_,j,lj,w⟩ := partner_close o b f (mem_filter.mp hz).2
    have q := card_le_one.mp c i (mem_closings.mpr li) j (mem_closings.mpr lj)
    subst j
    exact congrArg R.up (u.first w)
  unfold bonus
  exact (amount_mono ((min_le_left _ _).trans (show 300 *
    (partners H t (R.up x) (R.up y) (R.up d)).card ≤ 300 by omega))).trans_eq amount_300

end Erasure

def bonusCap (G : History Q) (t : ℕ) :=
  if Mixed G t ∧ (closings G t).card ≤ 1 then J else nu

theorem cap_range (G : History Q) (t : ℕ) :
    0 ≤ bonusCap G t ∧ bonusCap G t ≤ nu := by
  unfold bonusCap
  split <;> norm_num [nu,phi,J,xi,delta]

theorem BackedAt.mixed (p : BackedAt G t x) (q : Pair G t x y) (m : Mixed G t) :
    Fresh G t y := by
  obtain ⟨a,c,s,_,f⟩ := m
  rcases q.same s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  exact False.elim (p.2.notFresh f)

theorem Erasure.bonus_le [Fintype P] {R : Erasure H G v}
    (o : Offer H k t (R.up x) (R.up y) v (R.up d))
    (b : Boost H k t (R.up x) (R.up y) v) :
    bonus (partners H t (R.up x) (R.up y) (R.up d)).card ≤
    if Enhanced G t x then bonusCap G t else 0 := by
  by_cases u : (partners H t (R.up x) (R.up y) (R.up d)).Nonempty
  · obtain ⟨_,h⟩ := u
    rw [if_pos (Erasure.enhanced o b (mem_filter.mp h).2),bonusCap]
    split
    · next a =>
        have r := R.trace o
        exact Erasure.single_bonus o b (r.2.2.2.mixed r.1 a.1) a.2
    exact (bonus_range _).2
  rw [not_nonempty_iff_eq_empty.mp u,card_empty,bonus]
  simp only [mul_zero,Nat.zero_min,amount_zero]
  split
  · exact (cap_range _ _).1
  exact le_rfl

#print axioms Erasure.enhanced
#print axioms Erasure.bonus_le
end
end Aloha.Time
