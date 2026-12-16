import Events
/-! Eligibility for the two-deliveries account. -/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {i j k t u s : Nat}
  {S : Finset (Ticket P)} {q : Ticket P} {a b d x y : P}

def MatchingSingles (C : Scene P) (q : Ticket P) :=
  ∀ ⦃i⦄, i < q.s → Single C.now i q.x → Single (Orig C q) i q.x

theorem Good.targetPending (g : Good C q) (legal : Legal C.now)
    (same : MatchingSingles C q) : ¬Delivered C.now q.s q.x := by
  rintro ⟨i,l,p⟩
  have xj := (g.agree g.tgt.lt g.distinct.2.2.2.2.1).mpr g.tgt.start.1.left
  have old := same l p
  rcases Nat.lt_trichotomy i q.j with lt|eq|gt
  · exact legal p lt xj
  · subst i
    exact old.noPair g.tgt.start.1
  · exact g.tgt.kept gt l ⟨by
      have := g.tgt.start.1.ne
      rw [old,old]
      grind, q.x,q.x,fun w h => .inl ((old w).mp h)⟩

/-- Two distinct deliveries have taken place while no member of a triple
has yet paired. No condition on the third member's subsequent trajectory. -/
structure Second (H : History P) (k i j : Nat) (a b : P) : Prop where
  tr : WasTriple H k
  one : H k a
  two : H k b
  ne : a ≠ b
  old : k < i
  earlier : i < j
  first : Single H i a
  second : Single H j b
  fresh : ∀ x, H k x → Fresh H j x

def Survivor (H : History P) (k : Nat) := ∃ i j a b, Second H k i j a b

theorem Second.discount (h : Second H k i j a b) : Discount H k :=
  ⟨a,b,h.one,h.two,h.ne,(h.fresh _ h.one).mono (by have := h.old; have := h.earlier; omega),
     (h.fresh _ h.two).mono (by have := h.old; have := h.earlier; omega)⟩

theorem Second.terminal (h : Second H k i j a b) (legal : Legal H) :
    Forever H a ∧ Forever H b :=
  ⟨h.first.retired legal ((h.fresh _ h.one).mono (le_of_lt h.earlier)),
    h.second.retired legal (h.fresh _ h.two)⟩

theorem Second.cover (h : Second H k i j a b) (hx : H k x) (hy : H k y)
    (n : x ≠ y) : x = a ∨ x = b ∨ y = a ∨ y = b := by
  obtain ⟨u,v,w,tr⟩ := h.tr
  have := (tr.mem _).mp h.one
  have := (tr.mem _).mp h.two
  have := (tr.mem _).mp hx
  have := (tr.mem _).mp hy
  have := h.ne
  grind

theorem Second.neverCloses (h : Second H k i j a b) (legal : Legal H) (t : Nat) :
    ¬Internal H k t := by
  rintro ⟨x,y,hx,hy,p⟩
  have f := (h.terminal legal).1 (t+1)
  have g := (h.terminal legal).2 (t+1)
  rcases h.cover hx hy p.ne with rfl|rfl|rfl|rfl
  · exact f (Nat.lt_succ_self t) p
  · exact g (Nat.lt_succ_self t) p
  · exact f (Nat.lt_succ_self t) p.flip
  · exact g (Nat.lt_succ_self t) p.flip

theorem Second.noDeliveryCharge (h : Second H k i j a b) :
    ¬SpecialDelivery H k := by
  rintro ⟨u,d,e⟩
  obtain ⟨x,hx,n⟩ := e.paired
  have l : u ≤ i := le_of_not_gt (fun l => e.pending a h.one ⟨i,l,h.first⟩)
  exact n ((h.fresh _ hx).mono (le_trans l (le_of_lt h.earlier)))

theorem survivorUnused (r : Rows C k S) (legal : Legal C.now)
    (same : ∀ q ∈ S, MatchingSingles C q) (s : Survivor C.now k) :
    bill C S = 0 ∧ ¬SpecialDelivery C.now k ∧ Discount C.now k ∧
    ∀ t, ¬ Internal C.now k t := by
  obtain ⟨i,j,a,b,h⟩ := s
  refine ⟨Nat.eq_zero_of_le_zero (nothing ?_),h.noDeliveryCharge,h.discount,h.neverCloses legal⟩
  intro q hq
  have g := r.good hq
  have ht := h.fresh _ (r.source hq)
  have lt : j < q.s := lt_of_not_ge (fun l => g.finalSpent.notFresh l ht)
  have pend := g.targetPending legal (same q hq)
  obtain ⟨fa,fb⟩ := h.terminal legal
  rcases h.cover (r.source hq) (r.target hq) (r.tr hq).ab with e|e|e|e
  · exact r.noSource hq fa e
  · exact r.noSource hq fb e
  · exact pend ⟨i,lt_trans h.earlier lt,e.symm ▸ h.first⟩
  · exact pend ⟨j,lt,e.symm ▸ h.second⟩

#print axioms survivorUnused
end
end Aloha.Time
