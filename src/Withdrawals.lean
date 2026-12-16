import ExchangeFunding
import PartnerCharge

/-! The withdrawal rule, including the last deposit inside a D-payment.
Everything is computed at the closing slot of the actual history. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j k t T : ℕ} {a b d v x y : P}
  {A : ℕ → ℝ}

def Mixed (H : History P) (t : ℕ) :=
  ∃ x v, Pair H t x v ∧ ¬Fresh H t x ∧ Fresh H t v

def Joining (H : History P) (t : ℕ) :=
  ∃ x y, Pair H t x y ∧ Joins H t x y

def Earliest (H : History P) (k t : ℕ) :=
  Closes H k t ∧ ∀ j, Closes H j t → k ≤ j

def thirdD (H : History P) (k t : ℕ) (d : P) := ∃ x v, DClose H k t x v d

def takeD (H : History P) (A : ℕ → ℝ) (k t : ℕ) :=
  if h : ∃ d, thirdD H k t d then dNet H A k t h.choose else 0

def payout (H : History P) (A : ℕ → ℝ) (k t : ℕ) : ℝ :=
  if Closes H k t then
    if UU H t then (if Mark H k t then beta else beta') else
    if DD H t then takeD H A k t else
    if Mixed H t then win else
    if Joining H t ∧ Earliest H k t then 2*J else 0
  else 0

def closings (H : History P) (t : ℕ) := (range t).filter fun k => Closes H k t
def withdrawal (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  ∑ k ∈ closings H t, payout H A k t

@[simp] theorem mem_closings : k ∈ closings H t ↔ Closes H k t :=
  ⟨fun h => (mem_filter.mp h).2,fun c => mem_filter.mpr ⟨mem_range.mpr c.lt,c⟩⟩

theorem Closes.pair (c : Closes H k t) : ∃ a b, Pair H t a b := by
  obtain ⟨a,b,_,_,p⟩ := c.now
  exact ⟨a,b,p⟩

theorem Mixed.noU (m : Mixed H t) : ¬UU H t := by
  obtain ⟨x,v,p,n,_⟩ := m
  rintro ⟨a,b,q,f,g⟩
  have := p.same q
  grind

theorem DD.mixed (d : DD H t) : Mixed H t := by
  obtain ⟨a,b,p,r,g⟩ := d
  exact ⟨a,b,p,r.notFresh,g⟩

theorem Joins.paired (h : Joins H t a b) : ¬Fresh H t a ∧ ¬Fresh H t b := by
  obtain ⟨_,_,_,_,p,q,_⟩ := h
  exact ⟨fun f => f p.lt p.start.1,fun f => f q.lt q.start.1⟩

theorem Joining.old (j : Joining H t) : ¬UU H t ∧ ¬DD H t ∧ ¬Mixed H t := by
  obtain ⟨x,y,p,h⟩ := j
  have no : ∀ a, H t a → ¬Fresh H t a := by
    intro a u
    rcases (p.mem a).mp u with rfl|rfl
    · exact h.paired.1
    exact h.paired.2
  exact ⟨fun ⟨_,_,q,f,_⟩ => no _ q.left f,h.noD p,fun ⟨_,_,q,_,g⟩ => no _ q.right g⟩

theorem Earliest.unique (h : Earliest H k t) (e : Earliest H i t) : k = i :=
  Nat.le_antisymm (h.2 i e.1) (e.2 k h.1)

theorem Closes.first_exists (h : Closes H k t) : ∃ i, Earliest H i t := by
  have e : ∃ j, Closes H j t := ⟨k,h⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ q => Nat.find_min' e q⟩

theorem DD.third (u : DD H t) (m : Mark H k t) : ∃ d, thirdD H k t d := by
  obtain ⟨x,v,p,r,g⟩ := u
  obtain ⟨a,b⟩ := m.1.both p
  obtain ⟨d,q⟩ := Triple.thirdExists m.1.tr a b p.ne
  exact ⟨d,x,v,q,m,p,g,r⟩

theorem thirdD.unique {e : P} (h : thirdD H k t d) (g : thirdD H k t e) : d = e := by
  obtain ⟨x,v,p⟩ := h
  obtain ⟨a,b,q⟩ := g
  rcases p.pair.same q.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p.tr.first q.tr
  exact p.tr.first q.tr.swap

theorem payout_none (n : ¬Closes H k t) (A : ℕ → ℝ) : payout H A k t = 0 := by
  rw [payout,if_neg n]

theorem UU.payout (u : UU H t) (c : Closes H k t) (A : ℕ → ℝ) :
    Time.payout H A k t = if Mark H k t then beta else beta' := by
  rw [Time.payout,if_pos c,if_pos u]

theorem DClose.payout (h : DClose H k t x v d) (A : ℕ → ℝ) :
    Time.payout H A k t = dNet H A k t d := by
  have e : thirdD H k t d := ⟨x,v,h⟩
  have y : ∃ z, thirdD H k t z := ⟨d,e⟩
  rw [Time.payout,if_pos h.cl,if_neg h.dd.notUU,if_pos h.dd,takeD,dif_pos y,
    y.choose_spec.unique e]

theorem DD.unmarked (u : DD H t) (n : ¬Mark H k t) (A : ℕ → ℝ) :
    payout H A k t = 0 := by
  by_cases c : Closes H k t
  · rw [payout,if_pos c,if_neg u.notUU,if_pos u,takeD,dif_neg]
    rintro ⟨_,_,_,h⟩
    exact n h.mark
  exact payout_none c A

theorem Mixed.payout (m : Mixed H t) (n : ¬DD H t) (c : Closes H k t) (A : ℕ → ℝ) :
    Time.payout H A k t = win := by
  rw [Time.payout,if_pos c,if_neg m.noU,if_neg n,if_pos m]

theorem Joining.payout (j : Joining H t) (c : Closes H k t) (A : ℕ → ℝ) :
    Time.payout H A k t = if Earliest H k t then 2*J else 0 := by
  rw [Time.payout,if_pos c,if_neg j.old.1,if_neg j.old.2.1,if_neg j.old.2.2]
  simp [j]

theorem payout_entry (A : ℕ → ℝ) (k : ℕ) (l : t < T) :
    Entry H A T k (payout H A k t) := by
  by_cases c : Closes H k t
  · by_cases u : UU H t
    · rw [u.payout c]
      split
      · next m => exact .markedU l m u
      exact .supplementary l c u
    by_cases q : DD H t
    · by_cases m : Mark H k t
      · obtain ⟨d,x,v,h⟩ := q.third m
        rw [h.payout]
        exact .markedD l h
      rw [q.unmarked m]
      exact .none
    by_cases m : Mixed H t
    · rw [m.payout q c]
      obtain ⟨_,_,p,n,f⟩ := m
      exact .ordinary l c p n f q
    rw [payout,if_pos c,if_neg u,if_neg q,if_neg m]
    split
    · next j =>
        obtain ⟨⟨_,_,p,h⟩,_⟩ := j
        exact .joining l c p h
    exact .none
  rw [payout_none c]
  exact .none

#print axioms payout_entry
end
end Aloha.Time
