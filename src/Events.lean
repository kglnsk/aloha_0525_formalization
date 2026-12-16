import Table
/-! Delivery events and their special cases. -/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {i j k t u s : Nat}
  {S : Finset (Ticket P)} {q : Ticket P} {a b d x y : P}

def Single (H : History P) (i : Nat) (a : P) := ∀ w, H i w ↔ w = a
def Legal (H : History P) :=
  ∀ ⦃i a⦄, Single H i a → ∀ ⦃t⦄, i < t → ¬ H t a

def Delivered (H : History P) (t : Nat) (a : P) := ∃ i, i < t ∧ Single H i a
def Forever (H : History P) (a : P) := ∀ t, Fresh H t a
def Discount (H : History P) (k : Nat) :=
  ∃ a b, H k a ∧ H k b ∧ a ≠ b ∧ Fresh H k a ∧ Fresh H k b
def AnyFresh (H : History P) (k : Nat) := ∃ a, H k a ∧ Fresh H k a

theorem Single.hit (p : Single H i a) : H i a := (p a).mpr rfl

theorem Single.noPair (p : Single H i a) (g : Pair H i b d) : False :=
  g.ne (((p b).mp g.left).trans ((p d).mp g.right).symm)

theorem Single.unique (p : Single H i a) (g : Single H i b) : a = b := (g a).mp p.hit

theorem Single.retired (p : Single H i a) (l : Legal H) (f : Fresh H i a) :
    Forever H a := by
  intro t j b _ h
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact f lt h
  · subst j
    exact p.noPair h
  · exact l p gt h.left

theorem First.exists_before (h : ¬Fresh H t a) : ∃ i b, i < t ∧ First H i a b := by
  obtain ⟨b,i,lt,p⟩ := not_fresh h
  have ex : ∃ j, ∃ d, Pair H j a d := ⟨i,b,p⟩
  obtain ⟨d,g⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,d,lt_of_le_of_lt (Nat.find_min' ex ⟨b,p⟩) lt,
    g,fun _ e l q => Nat.find_min ex l ⟨e,q⟩⟩

theorem Reversible.notFresh (r : Reversible H t a) : ¬ Fresh H t a := by
  obtain ⟨_,_,p,_⟩ := r
  exact fun f => f p.lt p.start.1

theorem DD.notUU (d : DD H t) : ¬UU H t := by
  obtain ⟨a,b,p,r,_⟩ := d
  rintro ⟨x,y,h,fx,fy⟩
  have := p.same h
  have := r.notFresh
  grind

theorem DD.unique (d : DD H t) (m : Mark H i t) (n : Mark H j t) : i = j := by
  obtain ⟨_,a⟩ := m.2.resolve_left (fun f => d.notUU f.1)
  obtain ⟨_,b⟩ := n.2.resolve_left (fun f => d.notUU f.1)
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact False.elim (b ⟨i,l,m.1⟩)
  · exact e
  · exact False.elim (a ⟨j,l,n.1⟩)

theorem DD.existsMark (d : DD H t) (c : Closes H k t) : ∃ i, Mark H i t := by
  have ex : ∃ i, Closes H i t := ⟨k,c⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,.inr ⟨d,?_⟩⟩
  rintro ⟨i,l,h⟩
  exact Nat.find_min ex l h

/-- Enough information for charging Γ. The delivered point is unpaired,
every member was pending and the triple was still open at this delivery. -/
structure Delivery (H : History P) (k i : Nat) (d : P) : Prop where
  old : k < i
  member : H k d
  single : Single H i d
  fresh : Fresh H i d
  paired : ∃ a, H k a ∧ ¬Fresh H i a
  pending : ∀ a, H k a → ¬Delivered H i a
  intact : ∀ ⦃j⦄, j < i → ¬Internal H k j

def SpecialDelivery (H : History P) (k : Nat) := ∃ i d, Delivery H k i d

theorem Delivery.unique (f : Delivery H k i a) (g : Delivery H k j b) :
    i = j ∧ a = b := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact False.elim (g.pending a f.member ⟨i,l,f.single⟩)
  · subst j
    exact ⟨rfl,f.single.unique g.single⟩
  · exact False.elim (f.pending b g.member ⟨j,l,g.single⟩)

theorem Delivery.opened (h : Delivery H k i d) : ¬ Closed H k := by
  rintro ⟨j,l,p⟩
  exact h.intact (lt_trans l h.old) p

theorem Delivery.before (h : Delivery H k i d) (c : Closes H k t) : i < t := by
  rcases Nat.lt_trichotomy i t with l|e|l
  · exact l
  · obtain ⟨_,_,_,_,p⟩ := c.now
    subst t
    exact False.elim (h.single.noPair p)
  · exact False.elim (h.intact l c.now)

theorem Delivery.third (h : Delivery H k i x) (legal : Legal H)
    (c : Closes H k t) (tr : Triple H k d a b) (p : Pair H t a b) :
    x = d := by
  have := (tr.mem x).mp h.member
  have := legal h.single (h.before c)
  have := p.left
  have := p.right
  grind

theorem Delivery.noU (h : Delivery H k i d) (legal : Legal H)
    (c : Closes H k t) : ¬UU H t := by
  rintro ⟨a,b,p,fa,fb⟩
  obtain ⟨z,hz,n⟩ := h.paired
  have l := h.before c
  have nf : z ≠ d := fun e => n (e.symm ▸ h.fresh)
  have na : z ≠ a := fun e => n (e.symm ▸ fa.mono (Nat.le_of_lt l))
  have nb : z ≠ b := fun e => n (e.symm ▸ fb.mono (Nat.le_of_lt l))
  have nd := legal h.single l
  obtain ⟨ha,hb⟩ := c.both p
  obtain ⟨u,v,w,tr⟩ := c.tr
  have := (tr.mem a).mp ha
  have := (tr.mem b).mp hb
  have := (tr.mem d).mp h.member
  have := (tr.mem z).mp hz
  have := p.left
  have := p.right
  have := p.ne
  grind

theorem Rows.noSource (r : Rows C k S) (m : q ∈ S) (f : Forever C.now a) :
    through C q ≠ a :=
  fun e => (r.good m).finalSpent.notFresh (Nat.le_refl _) (e.symm ▸ f q.s)

theorem Rows.noExtraTarget (r : Rows C k S) (m : q ∈ S) (e : Extra C q)
    (f : Forever C.now a) : q.x ≠ a := by
  obtain ⟨u,_,p,_⟩ := (r.good m).atMark e.1
  intro eq
  exact f (u+1) (Nat.lt_succ_self u) (eq ▸ p.1)

theorem deliveryCost (r : Rows C k S) (legal : Legal C.now) (j : SpecialDelivery C.now k) :
    bill C S ≤ 2124 := by
  obtain ⟨_,_,h⟩ := j
  apply splitBill (n := 1200) (m := 924) r
  · intro _ _ g o
    exact ordinaryExcept g o h.opened h.member (fun _ m =>
      g.noSource m (h.single.retired legal h.fresh))
  · exact fun _ _ g e => extraAll g e

theorem deliveryNoD (r : Rows C k S) (legal : Legal C.now) (j : SpecialDelivery C.now k)
    (cl : Closes C.now k t) (p : Pair C.now t a b) (na : ¬Fresh C.now t a)
    (fb : Fresh C.now t b) (nd : ¬DD C.now t) : bill C S ≤ 600 := by
  obtain ⟨i,d,h⟩ := j
  have f := h.single.retired legal h.fresh
  have nxt := legal h.single (h.before cl)
  have db : d ≠ b := fun e => nxt (e.symm ▸ p.right)
  have da : d ≠ a := fun e => nxt (e.symm ▸ p.left)
  obtain ⟨ha,hb⟩ := cl.both p
  have all : ∀ x, C.now k x → x = a ∨ x = b ∨ x = d := by
    obtain ⟨u,v,w,tr⟩ := cl.tr
    have := (tr.mem a).mp ha
    have := (tr.mem b).mp hb
    have := (tr.mem d).mp h.member
    have := p.ne
    intro x hx
    have := (tr.mem x).mp hx
    grind
  have src : ∀ q ∈ S, through C q = a := by
    intro q m
    have := all _ (r.source m)
    have := r.noSource m f
    have := r.sourcePaired m cl
    grind
  have o : Ordinary C S := by
    intro q m e
    have := h.member
    have := (r.tr m).ab
    have := src q m
    have := all _ (r.target m)
    have := r.noExtraTarget m e f
    have := noMarkTarget r m e p na fb nd
    grind
  exact oneSource r o cl.opened src

/-- At a closing joining different live reversible origins both origins
split here. A previous ordinary charge cannot have used either source. -/
def Joins (H : History P) (t : Nat) (a b : P) :=
  ∃ i j x y, Live H t i a x ∧ Live H t j b y ∧
    Fresh H i x ∧ Fresh H j y ∧ x ≠ b ∧ y ≠ a

theorem joinCost (r : Rows C k S) (cl : Closes C.now k t) (p : Pair C.now t a b)
    (joins : Joins C.now t a b) : bill C S ≤ 1524 := by
  obtain ⟨i,j,x,y,la,lb,_,_,xb,ya⟩ := joins
  have sa : Split C.now t i a x := ⟨la,p.cuts la.start.1.ne xb⟩
  have sb : Split C.now t j b y := ⟨lb,p.flip.cuts lb.start.1.ne ya⟩
  obtain ⟨ha,hb⟩ := cl.both p
  apply splitBill (n := 600) (m := 924) r
  · intro T _ g o
    have miss : ∀ q ∈ T, through C q ≠ a ∧ through C q ≠ b := by
      intro q m
      obtain ⟨z,h,_⟩ := (g.good m).ordinarySplit (o q m)
      have := g.before m cl
      constructor
      · intro e
        rw [e] at h
        have := (h.unique sa).2.2
        omega
      · intro e
        rw [e] at h
        have := (h.unique sb).2.2
        omega
    by_cases ne : T.Nonempty
    · obtain ⟨q,m⟩ := ne
      exact oneSource g o cl.opened (a := through C q)
        (fun w hw => (g.tr m).only ha hb p.ne (miss q m).1 (miss q m).2
          (g.source hw) (miss w hw).1 (miss w hw).2)
    · exact nothing (fun q hq => ne ⟨q,hq⟩)
  · exact fun _ _ g e => extraAll g e

#print axioms deliveryCost
#print axioms deliveryNoD
#print axioms joinCost
end
end Aloha.Time
