import Occupants

/-! Second distinct partners in a labelled transcript. A delivered partner
remains in the history. An edge is made only when both counters rise. -/
namespace Aloha.Time
variable {P : Type} {H : History P} {i j t u : ℕ} {a b c d : P}

def Multiple (H : History P) (t : ℕ) (a : P) :=
  ∃ b c, Earlier H t a b ∧ Earlier H t a c ∧ b ≠ c

def NewPartner (H : History P) (t : ℕ) (a : P) :=
  ¬Multiple H t a ∧ Multiple H (t+1) a

def Link (H : History P) (t : ℕ) (a b : P) :=
  Pair H t a b ∧ NewPartner H t a ∧ NewPartner H t b

def MatchAt (H : History P) (t : ℕ) := ∃ a b, Link H t a b
def Late (H : History P) (i t : ℕ) :=
  ∃ a b, Link H i a b ∧ Single H t a ∧ Delivered H t b
def PaidAt (H : History P) (t : ℕ) := ∃ i, i < t ∧ Late H i t

theorem Earlier.mono (e : Earlier H i a b) (l : i ≤ t) : Earlier H t a b := by
  obtain ⟨j,h,p⟩ := e
  exact ⟨j,h.trans_le l,p⟩

theorem Earlier.flip (e : Earlier H i a b) : Earlier H i b a := by
  obtain ⟨j,h,p⟩ := e
  exact ⟨j,h,p.flip⟩

theorem earlier_step : Earlier H (t+1) a b ↔ Earlier H t a b ∨ Pair H t a b := by
  constructor
  · rintro ⟨j,l,p⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|rfl
    · exact .inl ⟨j,q,p⟩
    exact .inr p
  rintro (e|p)
  · exact e.mono (by omega)
  exact ⟨t,by omega,p⟩

theorem delivered_step : Delivered H (t+1) a ↔ Delivered H t a ∨ Single H t a := by
  constructor
  · rintro ⟨j,l,p⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|rfl
    · exact .inl ⟨j,q,p⟩
    exact .inr p
  rintro (⟨j,l,p⟩|p)
  · exact ⟨j,by omega,p⟩
  exact ⟨t,by omega,p⟩

theorem Legal.remaining (l : Legal H) (p : H t a) : ¬Delivered H t a := by
  rintro ⟨j,q,h⟩
  exact l h q p

theorem Multiple.mono (e : Multiple H i a) (l : i ≤ t) : Multiple H t a := by
  obtain ⟨b,c,h,g,u⟩ := e
  exact ⟨b,c,h.mono l,g.mono l,u⟩

theorem Multiple.notFresh (e : Multiple H i a) : ¬Fresh H i a := by
  obtain ⟨_,_,p,_⟩ := e
  exact fun f => f.earlier p

theorem Live.one (p : Live H t i a b) : ¬Multiple H t a := by
  rintro ⟨x,y,⟨_,m,h⟩,⟨_,l,g⟩,d⟩
  exact d ((p.only m h).symm.trans (p.only l g))

theorem NewPartner.change (p : NewPartner H t a) :
    ∃ b c, Pair H t a b ∧ Earlier H t a c ∧ b ≠ c := by
  obtain ⟨n,b,c,q,r,d⟩ := p
  rcases earlier_step.mp q with q|q <;> rcases earlier_step.mp r with r|r
  · exact False.elim (n ⟨b,c,q,r,d⟩)
  · exact ⟨c,b,r,q,d.symm⟩
  · exact ⟨b,c,q,r,d⟩
  exact False.elim (d (q.unique r))

theorem NewPartner.pair (p : NewPartner H t a) : ∃ b, Pair H t a b := by
  obtain ⟨b,_,h,_⟩ := p.change
  exact ⟨b,h⟩

theorem Pair.second (h : Pair H t a b) :
    NewPartner H t a ↔ ¬Fresh H t a ∧ ¬Multiple H t a ∧ ¬Earlier H t a b := by
  constructor
  · intro p
    obtain ⟨x,c,g,r,d⟩ := p.change
    obtain rfl := h.unique g
    exact ⟨fun f => f.earlier r,p.1,fun e => p.1 ⟨_,_,e,r,d⟩⟩
  rintro ⟨f,n,e⟩
  obtain ⟨c,r⟩ := not_fresh f
  exact ⟨n,_,_,earlier_step.mpr (.inr h),r.mono (by omega),fun u => e (u ▸ r)⟩

theorem NewPartner.unique (p : NewPartner H t a) (q : NewPartner H u a) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · exact False.elim (q.1 (p.2.mono h))
  · exact h
  exact False.elim (p.1 (q.2.mono h))

theorem Link.flip (p : Link H t a b) : Link H t b a :=
  ⟨p.1.flip,p.2.2,p.2.1⟩

theorem Link.unique (p : Link H t a b) (q : Link H u a c) : t = u ∧ b = c := by
  obtain rfl := p.2.1.unique q.2.1
  exact ⟨rfl,p.1.unique q.1⟩

theorem Pair.match_iff (p : Pair H t a b) :
    MatchAt H t ↔ NewPartner H t a ∧ NewPartner H t b := by
  refine ⟨?_,fun h => ⟨_,_,p,h⟩⟩
  rintro ⟨x,y,h⟩
  rcases p.same h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.2
  exact h.flip.2

theorem Late.only (h : Late H i t) (q : Late H j t) : i = j := by
  obtain ⟨a,b,e,f,_⟩ := h
  obtain ⟨c,d,g,k,_⟩ := q
  obtain rfl := f.unique k
  exact (e.unique g).1

theorem PaidAt.partners (h : PaidAt H t) (s : Single H t a) :
    Multiple H t a ∧ ∃ b, Earlier H t a b ∧ Delivered H t b := by
  obtain ⟨i,l,c,b,e,f,d⟩ := h
  obtain rfl := s.unique f
  exact ⟨e.2.1.2.mono l,b,⟨i,l,e.1⟩,d⟩

#print axioms Link.unique
#print axioms PaidAt.partners
end Aloha.Time
