import Std
/-!
Actual transmitters in the changed trajectory. Time is the slot index.
A stopped history may be extended by empty slots. "Fresh" only asserts the
absence of an earlier pair. When used at a pair the point is still pending.
-/
namespace Aloha.Time
abbrev History (P : Type) := Nat → P → Prop
variable {P : Type} {H : History P} {i j k t u s : Nat} {a b c d x y z : P}

structure Pair (H : History P) (i : Nat) (a b : P) : Prop where
  ne : a ≠ b
  mem : ∀ p, H i p ↔ p = a ∨ p = b

structure Triple (H : History P) (i : Nat) (a b c : P) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  mem : ∀ p, H i p ↔ p = a ∨ p = b ∨ p = c

theorem Pair.left (h : Pair H i a b) : H i a := (h.mem a).mpr (.inl rfl)
theorem Pair.right (h : Pair H i a b) : H i b := (h.mem b).mpr (.inr rfl)
theorem Pair.flip (h : Pair H i a b) : Pair H i b a :=
  ⟨h.ne.symm,fun p => (h.mem p).trans or_comm⟩

theorem Pair.same (h : Pair H i a b) (g : Pair H i c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have := (g.mem a).mp h.left
  have := (g.mem b).mp h.right
  have := h.ne
  grind

theorem Pair.unique (h : Pair H i a b) (g : Pair H i a d) : b = d := by
  have := h.same g
  grind

theorem Triple.left (h : Triple H i a b c) : H i a := (h.mem a).mpr (.inl rfl)
theorem Triple.mid (h : Triple H i a b c) : H i b := (h.mem b).mpr (.inr (.inl rfl))
theorem Triple.right (h : Triple H i a b c) : H i c := (h.mem c).mpr (.inr (.inr rfl))
theorem Triple.swap (h : Triple H i a b c) : Triple H i a c b :=
  ⟨h.ac,h.ab,h.bc.symm,by intro w; rw [h.mem]; grind⟩
theorem Triple.cycle (h : Triple H i a b c) : Triple H i b c a :=
  ⟨h.bc,h.ab.symm,h.ac.symm,by intro w; rw [h.mem]; grind⟩
theorem Triple.first (h : Triple H i a b c) (g : Triple H i d b c) : a = d :=
  ((g.mem a).mp h.left).resolve_right (not_or_intro h.ab h.ac)
theorem Triple.notPair (h : Triple H i a b c) (g : Pair H i x y) : False := by
  have := (g.mem a).mp h.left
  have := (g.mem b).mp h.mid
  have := (g.mem c).mp h.right
  have := h.ab
  have := h.ac
  have := h.bc
  grind

def Fresh (H : History P) (t : Nat) (a : P) :=
  ∀ ⦃i b⦄, i < t → ¬ Pair H i a b

def Earlier (H : History P) (t : Nat) (a b : P) :=
  ∃ i, i < t ∧ Pair H i a b

theorem Fresh.mono (h : Fresh H t a) (l : s ≤ t) : Fresh H s a :=
  fun _ _ i => h (Nat.lt_of_lt_of_le i l)

theorem Fresh.earlier (h : Fresh H t a) : ¬ Earlier H t a b := by
  rintro ⟨i,l,p⟩
  exact h l p

theorem not_fresh (h : ¬Fresh H t a) : ∃ b, Earlier H t a b := by
  unfold Fresh at h
  exact Classical.byContradiction fun n => h (fun i b l p => n ⟨b,i,l,p⟩)

def First (H : History P) (i : Nat) (a b : P) := Pair H i a b ∧ Fresh H i a

theorem First.unique (h : First H i a b) (g : First H j a c) :
    i = j ∧ b = c := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact False.elim (g.2 l h.1)
  · subst j
    exact ⟨rfl,h.1.unique g.1⟩
  · exact False.elim (h.2 l g.1)

/-- The split predicate includes both success and a pair with a different point. -/
def Cuts (H : History P) (s : Nat) (a b : P) :=
  (H s a ↔ ¬ H s b) ∧ ∃ c d, ∀ e, H s e → e = c ∨ e = d

theorem Cuts.flip (h : Cuts H s a b) : Cuts H s b a :=
  ⟨by have := h.1; grind,h.2⟩

theorem Pair.cuts (h : Pair H s a c) (n : a ≠ b) (m : b ≠ c) :
    Cuts H s a b := by
  refine ⟨?_,a,c,fun e => (h.mem e).mp⟩
  rw [h.mem,h.mem]
  grind

structure Live (H : History P) (t i : Nat) (a b : P) : Prop where
  lt : i < t
  start : First H i a b
  kept : ∀ ⦃u⦄, i < u → u < t → ¬ Cuts H u a b

def Reversible (H : History P) (t : Nat) (a : P) :=
  ∃ i b, Live H t i a b ∧ Fresh H i b

structure Split (H : History P) (s i : Nat) (a b : P) : Prop extends Live H s i a b where
  cuts : Cuts H s a b

theorem Live.only (h : Live H t i a b) (l : j < t) (p : Pair H j a c) :
    b = c := by
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact False.elim (h.start.2 lt p)
  · subst j
    exact h.start.1.unique p
  · exact Classical.byContradiction fun ne =>
      h.kept gt l (p.cuts h.start.1.ne ne)

theorem Live.flip (h : Live H t i a b) (f : Fresh H i b) : Live H t i b a :=
  ⟨h.lt,⟨h.start.1.flip,f⟩,fun _ l m p => h.kept l m p.flip⟩

theorem Split.flip (h : Split H s i a b) (f : Fresh H i b) : Split H s i b a :=
  ⟨h.toLive.flip f,h.cuts.flip⟩

theorem Split.unique (h : Split H s i a b) (g : Split H t j a c) :
    i = j ∧ b = c ∧ s = t := by
  obtain ⟨rfl,rfl⟩ := h.start.unique g.start
  refine ⟨rfl,rfl,?_⟩
  rcases Nat.lt_trichotomy s t with l|e|l
  · exact False.elim (g.kept h.lt l h.cuts)
  · exact e
  · exact False.elim (h.kept g.lt l g.cuts)

/-- The inserted point need not be a first member. Neither member of a
split origin can be free or active in a reversible origin later. -/
def Spent (H : History P) (s : Nat) (a : P) :=
  (∃ b, Earlier H s a b) ∧ ∀ ⦃t⦄, s < t → ¬Reversible H t a

theorem Split.spent (h : Split H s i a b) : Spent H s a := by
  refine ⟨⟨b,i,h.lt,h.start.1⟩,?_⟩
  rintro t l ⟨j,c,g,_⟩
  obtain ⟨rfl,rfl⟩ := h.start.unique g.start
  exact g.kept h.lt l h.cuts

theorem Split.mateSpent (h : Split H s i a b) : Spent H s b := by
  refine ⟨⟨a,i,h.lt,h.start.1.flip⟩,?_⟩
  rintro t l ⟨j,c,g,fc⟩
  have e := g.only (Nat.lt_trans h.lt l) h.start.1.flip
  subst c
  exact h.spent.2 l ⟨j,b,g.flip fc,g.start.2⟩

theorem Spent.notFresh (h : Spent H s a) (l : s ≤ t) : ¬ Fresh H t a := by
  obtain ⟨b,e⟩ := h.1
  exact fun f => (f.mono l).earlier e

def Internal (H : History P) (k t : Nat) :=
  ∃ x y, H k x ∧ H k y ∧ Pair H t x y

def Closed (H : History P) (k : Nat) := ∃ i, i < k ∧ Internal H k i

def WasTriple (H : History P) (k : Nat) := ∃ a b c, Triple H k a b c

structure Closes (H : History P) (k t : Nat) : Prop where
  tr : WasTriple H k
  lt : k < t
  now : Internal H k t
  first : ∀ ⦃j⦄, j < t → ¬ Internal H k j

theorem Closes.opened (h : Closes H k t) : ¬Closed H k := by
  rintro ⟨i,l,g⟩
  exact h.first (Nat.lt_trans l h.lt) g

theorem Closes.unique (h : Closes H k t) (g : Closes H k u) : t = u := by
  rcases Nat.lt_trichotomy t u with l|e|l
  · exact False.elim (g.first l h.now)
  · exact e
  · exact False.elim (h.first l g.now)

theorem Closes.both (h : Closes H k t) (p : Pair H t a b) : H k a ∧ H k b := by
  obtain ⟨x,y,hx,hy,g⟩ := h.now
  have := p.same g
  grind

/-- Only the observation at the current slot and the past are needed for marks. -/
def UU (H : History P) (t : Nat) :=
  ∃ x y, Pair H t x y ∧ Fresh H t x ∧ Fresh H t y

def DD (H : History P) (t : Nat) :=
  ∃ x y, Pair H t x y ∧ Reversible H t x ∧ Fresh H t y

def Mark (H : History P) (k t : Nat) :=
  Closes H k t ∧
  ((UU H t ∧ ¬∃ i j, i < j ∧ j < k ∧ Closes H i t ∧ Closes H j t) ∨
   (DD H t ∧ ¬∃ i, i < k ∧ Closes H i t))

theorem Mark.eligible (m : Mark H k t) (p : Pair H t a b) :
    (Fresh H t a ∨ Reversible H t a) ∧ (Fresh H t b ∨ Reversible H t b) ∧
    (Fresh H t a ∨ Fresh H t b) := by
  rcases m.2 with ⟨⟨x,y,h,f,g⟩,_⟩|⟨⟨x,y,h,f,g⟩,_⟩ <;>
    have e := h.same p <;> grind

theorem Mark.atMostTwo (m : Mark H i t) (n : Mark H j t) (o : Mark H k t) :
    i = j ∨ i = k ∨ j = k := by
  have last : ∀ ⦃x y z⦄, Mark H x t → Mark H y t → Mark H z t → x < y → y < z → False := by
    intro x y z f g h l u
    rcases h.2 with ⟨_,bad⟩|⟨_,bad⟩
    · exact bad ⟨x,y,l,u,f.1,g.1⟩
    · exact bad ⟨y,u,g.1⟩
  grind

/-- Any closing after a charge is strictly after its split. -/
def SafeTo (H : History P) (k s : Nat) :=
  k < s ∧ ∀ ⦃t⦄, k < t → t ≤ s → ¬Internal H k t

theorem SafeTo.before (h : SafeTo H k s) (g : Closes H k t) : s < t :=
  Nat.lt_of_not_ge (fun l => h.2 g.lt l g.now)

theorem Mark.excludes (m : Mark H k t) (safe : SafeTo H k s) (e : Spent H s a)
    (p : Pair H t a b) : False := by
  have l := safe.before m.1
  exact (m.eligible p).1.elim (e.notFresh (Nat.le_of_lt l)) (e.2 l)

theorem Triple.outsiders (h : Triple H k a b c) (g : Closes H k t)
    (exc : ∀ d, ¬Pair H t a d) : Pair H t b c := by
  obtain ⟨x,y,hx,hy,p⟩ := g.now
  have nx : x ≠ a := fun e => exc y (e ▸ p)
  have ny : y ≠ a := fun e => exc x (e ▸ p.flip)
  have := (h.mem x).mp hx
  have := (h.mem y).mp hy
  have := p.ne
  rcases (show (x = b ∧ y = c) ∨ (x = c ∧ y = b) by grind) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact p.flip

#print axioms Split.unique
#print axioms Split.mateSpent
#print axioms Mark.atMostTwo
end Aloha.Time
