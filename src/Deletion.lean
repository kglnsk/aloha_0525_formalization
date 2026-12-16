import Std
/-!
Deleting two points. The index type I ranges over all old collision slots.
H i a means that packet a transmitted in slot i. B marks the transmitters
in the current clearance. There is no finiteness bound on either type.
-/
namespace Aloha
variable {P I : Type} (H : I → P → Prop) (B : P → Prop)

def Two (S : P → Prop) := ∃ a b, S a ∧ S b ∧ a ≠ b

def Pair (a b : P) :=
  a ≠ b ∧ ∃ i, ∀ u, H i u ↔ u = a ∨ u = b

def Triple (a b c : P) :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ i, ∀ u, H i u ↔ u = a ∨ u = b ∨ u = c

/-- Absence of an open witness. Every triple with p and x has an internal pair. -/
def Nonedge (p x : P) :=
  ∀ c, Triple H p x c → Pair H p x ∨ Pair H p c ∨ Pair H x c

/-- The order (p,z) is active, both points are outside, and p lies in R°.
The last condition concerns P_i(y): after deletion only y inside B remains. -/
structure Vertex (p z : P) : Prop where
  outside : ¬B p
  mateOut : ¬B z
  origin : Pair H p z
  onlyMate : ∀ a, Pair H p a → a = z
  tight : ∀ i y, B y → (∀ a, (H i a ∧ a ≠ p ∧ a ≠ z) ↔ a = y) → H i p

/-- The exceptional family Q. -/
def Defect (p z : P) (i : I) :=
  Two (fun a => H i a ∧ a ≠ p ∧ a ≠ z) ∧
  ¬ Two (fun a => H i a ∧ ¬ B a ∧ a ≠ p)

/-- A vertex of either graph. In the special graph the current
packet y has an old partner d, the sole exterior point in each defect.
We only need its membership, not uniqueness or the undelivered flag. -/
def Allowed (p z : P) :=
  (∀ i, ¬ Defect H B p z i) ∨
  (∃ y d, B y ∧ Pair H d y ∧ ¬ B d ∧ ∀ i, Defect H B p z i → H i d ∧ d ≠ p)

def Remaining (p x : P) (i : I) (a : P) :=
  H i a ∧ ¬B a ∧ a ≠ p ∧ a ≠ x

def Sole (p x : P) (i : I) (d : P) :=
  ∀ a, Remaining H B p x i a ↔ a = d

def Miss (i : I) := ∀ a, H i a → ¬ B a

def Group (p x d : P) := ∃ i, Sole H B p x i d ∧ Miss H B i

variable {H B} {p z x v : P}

theorem notMateOfBackground (hp : Vertex H B p z) {y : P} (hy : B y) :
    ¬ Pair H z y := by
  rintro ⟨_,i,hi⟩
  have pn := hp.origin.1
  have py : p ≠ y := by exact fun e => hp.outside (e.symm ▸ hy)
  have zy : z ≠ y := by exact fun e => hp.mateOut (e.symm ▸ hy)
  have h := hp.tight i y hy (by intro a; rw [hi]; grind)
  exact (hi p).mp h |>.elim pn py

/-- If the entire old collision fits inside {p,x,r}, then at least one of
the surviving mates occurs in it. The case r=p or r=x is included. -/
theorem containsMate (hp : Vertex H B p z) (hx : Vertex H B x v)
    (px : p ≠ x) (xz : x ≠ z) (ne : Nonedge H p x)
    {i : I} (hi : Two (H i)) (r : P)
    (cover : ∀ a, H i a → a = p ∨ a = x ∨ a = r) :
    H i z ∨ H i v := by
  have noPX : ¬ Pair H p x := fun h => xz (hp.onlyMate x h)
  have recoverP : ∀ a, Pair H p a → H i a → H i z := by
    intro a ha h; exact hp.onlyMate a ha ▸ h
  have recoverX : ∀ a, Pair H x a → H i a → H i v := by
    intro a ha h; exact hx.onlyMate a ha ▸ h
  obtain ⟨a,b,ha,hb,ab⟩ := hi
  by_cases ip : H i p
  · by_cases ix : H i x
    · by_cases c : H i r ∧ p ≠ r ∧ x ≠ r
      · have tr : Triple H p x r :=
          ⟨px,c.2.1,c.2.2,i,by intro u; grind⟩
        rcases ne r tr with bad | pr | xr
        · exact False.elim (noPX bad)
        · exact Or.inl (recoverP _ pr c.1)
        · exact Or.inr (recoverX _ xr c.1)
      · exact False.elim (noPX ⟨px,i,by intro u; grind⟩)
    · apply Or.inl
      have : H i r ∧ p ≠ r := by grind
      exact recoverP r ⟨this.2,i,by intro u; grind⟩ this.1
  · apply Or.inr
    have : H i r ∧ H i x ∧ x ≠ r := by grind
    exact recoverX r ⟨this.2.2,i,by intro u; grind⟩ this.1

/-- The two graph branches, formulated without assuming the identity of
the partner of the compulsory packet. -/
def InGraph (H : I → P → Prop) (B : P → Prop) (p z : P) :=
  (∀ i, ¬ Defect H B p z i) ∨
  ((∃ y e, B y ∧ Pair H e y) ∧
   ∃ d, ¬ B d ∧ d ≠ p ∧ ∀ i, Defect H B p z i → H i d)

theorem graphAllowed (hp : Vertex H B p z) (hg : InGraph H B p z) :
    Allowed H B p z := by
  rcases hg with ok | ⟨⟨y,e,hy,he⟩,d,hd,dp,allD⟩
  · exact Or.inl ok
  have ep : e ≠ p := by
    intro eq
    subst e
    exact hp.mateOut (hp.onlyMate y he ▸ hy)
  have ez : e ≠ z := by
    intro eq
    subst e
    exact notMateOfBackground hp hy he
  obtain ⟨ey,i,hi⟩ := he
  have op := hp.outside
  have oz := hp.mateOut
  have bad : Defect H B p z i := by
    constructor
    · exact ⟨e, y, by grind, by grind, ey⟩
    · rintro ⟨a,b,ha,hb,ab⟩
      grind
  have de : d = e := by have := allD i bad; grind
  subst e
  exact Or.inr ⟨y,d,hy,⟨ey,i,hi⟩,hd,fun j hj => ⟨allD j hj,dp⟩⟩

/-- All indices in the full group, even ones met by the background. -/
theorem fullGroup (hp : Vertex H B p z) (hx : Vertex H B x v)
    (gx : InGraph H B x v) (zv : z ≠ v)
    {i : I} (hi : Two (H i)) (hs : Sole H B p x i z) : H i p := by
  apply Classical.byContradiction
  intro np
  have ⟨iz,oz,zp,zx⟩ := (hs z).mpr rfl
  have ov := hx.mateOut
  have ox := hx.outside
  have kept : ∀ a, H i a → ¬ B a → a ≠ x → a = z := by
    intro a ia oa ax
    exact (hs a).mp ⟨ia,oa,by grind,ax⟩
  have nv : ¬ H i v := fun iv => zv (kept v iv ov (Ne.symm hx.origin.1)).symm
  have another : ∃ a, H i a ∧ a ≠ x ∧ a ≠ z := by
    apply Classical.byContradiction
    intro gone
    have ix : H i x := by
      obtain ⟨a,b,ha,hb,ab⟩ := hi
      grind
    have hxz : Pair H x z := ⟨Ne.symm zx,i,by intro u; grind⟩
    exact zv (hx.onlyMate z hxz)
  obtain ⟨a,ia,ax,az⟩ := another
  have bad : Defect H B x v i := by
    constructor
    · exact ⟨a,z,⟨ia,ax,by grind⟩,⟨iz,zx,zv⟩,az⟩
    · rintro ⟨b,c,hb,hc,bc⟩
      exact bc ((kept b hb.1 hb.2.1 hb.2.2).trans (kept c hc.1 hc.2.1 hc.2.2).symm)
  rcases graphAllowed hx gx with ok | ⟨y,d,hy,pair,od,dd⟩
  · exact ok i bad
  · have eq := kept d (dd i bad).1 od (dd i bad).2
    exact notMateOfBackground hp hy (eq ▸ pair)

theorem ownGroup (hp : Vertex H B p z) (zx : z ≠ x) :
    Group H B p x z := by
  obtain ⟨pn,i,hi⟩ := hp.origin
  have oz := hp.mateOut
  have op := hp.outside
  exact ⟨i, by intro a; unfold Remaining; grind, by intro a; grind⟩

theorem swapSole {i : I} {d : P} (h : Sole H B p x i d) : Sole H B x p i d := by
  intro a
  rw [← h a]
  unfold Remaining
  grind

/-- Combinatorial conditions for transferring a pair.
1. W₀ is empty. 2. Exactly the two distinct surviving mates label missed
groups. 3. Each deleted point meets the entire group of its mate. -/
theorem doubleDeletion
    (hist : ∀ i, Two (H i)) (clear : ¬ Two B)
    (hp : Vertex H B p z) (hx : Vertex H B x v)
    (gp : InGraph H B p z) (gx : InGraph H B x v)
    (px : p ≠ x) (pv : p ≠ v) (zx : z ≠ x) (zv : z ≠ v)
    (ne : Nonedge H p x) :
    (∀ i, ∃ d, Remaining H B p x i d) ∧
    (z ≠ v ∧ ∀ d, Group H B p x d ↔ d = z ∨ d = v) ∧
    (∀ i, Sole H B p x i z → H i p) ∧
    (∀ i, Sole H B p x i v → H i x) := by
  have rZ : ∀ i, H i z → Remaining H B p x i z :=
    fun _ h => ⟨h,hp.mateOut,Ne.symm hp.origin.1,zx⟩
  have rV : ∀ i, H i v → Remaining H B p x i v :=
    fun _ h => ⟨h,hx.mateOut,Ne.symm pv,Ne.symm hx.origin.1⟩
  have dich := fun i => containsMate hp hx px (Ne.symm zx) ne (hist i)
  refine ⟨?_,⟨zv,?_⟩,fun i h => fullGroup hp hx gx zv (hist i) h,
    fun i h => fullGroup hx hp gp (Ne.symm zv) (hist i) (swapSole h)⟩
  · intro i
    apply Classical.byContradiction
    intro fail
    have one : ∀ a b, B a → B b → a = b := by
      intro a b ha hb
      exact Classical.byContradiction fun ab => clear ⟨a,b,ha,hb,ab⟩
    have rest : ∀ a, H i a → a = p ∨ a = x ∨ B a := by
      intro a ha
      by_cases h : a = p ∨ a = x ∨ B a
      · exact h
      · exact False.elim (fail ⟨a,ha,by grind,by grind,by grind⟩)
    have cover : ∃ r, ∀ a, H i a → a = p ∨ a = x ∨ a = r := by
      by_cases h : ∃ a, B a
      · obtain ⟨a,ha⟩ := h
        exact ⟨a,by intro u hu; specialize rest u hu; grind⟩
      · exact ⟨p,by intro u hu; specialize rest u hu; grind⟩
    obtain ⟨r,h⟩ := cover
    exact (dich i r h).elim (fun iz => fail ⟨z,rZ i iz⟩) (fun iv => fail ⟨v,rV i iv⟩)
  · intro d
    constructor
    · rintro ⟨i,sole,miss⟩
      have cover : ∀ a, H i a → a = p ∨ a = x ∨ a = d := by
        intro a ha
        by_cases ap : a = p
        · exact Or.inl ap
        by_cases ax : a = x
        · exact Or.inr (Or.inl ax)
        exact Or.inr (Or.inr ((sole a).mp ⟨ha,miss a ha,ap,ax⟩))
      exact (dich i d cover).elim
        (fun iz => Or.inl ((sole z).mp (rZ i iz)).symm)
        (fun iv => Or.inr ((sole v).mp (rV i iv)).symm)
    · rintro (rfl | rfl)
      · exact ownGroup hp zx
      · obtain ⟨i,h,m⟩ := ownGroup hx (Ne.symm pv)
        exact ⟨i,swapSole h,m⟩

#print axioms doubleDeletion

/-- Slot families A_i, P_i and P_i(y); R here denotes a query index. -/
def EmptyAfter (H : I → P → Prop) (p z : P) (R : I) :=
  ∀ a, H R a → a = p ∨ a = z

def SingleAfter (H : I → P → Prop) (p z y : P) (R : I) :=
  ∀ a, (H R a ∧ a ≠ p ∧ a ≠ z) ↔ a = y

/-- Slot families defining V and T*. -/
def Part (H : I → P → Prop) (B : P → Prop) (p x z : P) (i : I) :=
  Sole H B p x i z ∧ Miss H B i

/-- Hitting every query in family F. J i means that the candidate
position under consideration lies inside the old query indexed by i. -/
def Hits (F J : I → Prop) := ∀ i, F i → J i

/-- Inclusions between the index families after deletion. -/
theorem indexFamilies (hist : ∀ i, Two (H i)) (hp : Vertex H B p z)
    (hx : Vertex H B x v) (zx : z ≠ x) (i : I) :
    (EmptyAfter H p z i → Part H B p x z i) ∧
    (Part H B p x z i → EmptyAfter H p z i ∨ ∃ y, SingleAfter H p z y i) ∧
    ((∃ y, B y ∧ SingleAfter H p z y i) → Sole H B p x i z) := by
  obtain ⟨a,b,ha,hb,ab⟩ := hist i
  have pz := hp.origin.1
  have op := hp.outside
  have oz := hp.mateOut
  have ox := hx.outside
  refine ⟨?_,?_,?_⟩
  · intro h
    unfold EmptyAfter at h
    exact ⟨by intro u; unfold Remaining; grind,by intro u; grind⟩
  · rintro ⟨h,m⟩
    unfold Sole Remaining at h
    unfold Miss at m
    by_cases ix : H i x ∧ x ≠ p
    · exact Or.inr ⟨x,by intro u; grind⟩
    · exact Or.inl (by intro u; grind)
  · rintro ⟨y,hy,h⟩
    have py : p ≠ y := by grind
    have zy : z ≠ y := by grind
    unfold SingleAfter at h
    have iz : H i z := by
      apply Classical.byContradiction
      intro nz
      have ap : Pair H p y := ⟨py,i,by intro u; grind⟩
      exact zy (hp.onlyMate y ap).symm
    intro u
    unfold Remaining
    grind

/-- For an arbitrary candidate position the first two implications give
S ⊆ V ⊆ A (intersect all three with B). The last gives T* ⊆ R° ∪ (A ∖ R)
after intersection with the exterior. R is the candidate's membership in R_i.
No integration or assumptions on the metric space are needed here. -/
theorem envelopes (hist : ∀ i, Two (H i)) (hp : Vertex H B p z)
    (hx : Vertex H B x v) (zx : z ≠ x) (J : I → Prop) (R : Prop) :
    (Hits (fun i => EmptyAfter H p z i ∨ ∃ y, SingleAfter H p z y i) J →
      Hits (Part H B p x z) J) ∧
    (Hits (Part H B p x z) J → Hits (EmptyAfter H p z) J) ∧
    (Hits (fun i => Sole H B p x i z) J →
       (R ∧ Hits (fun i => ∃ y, B y ∧ SingleAfter H p z y i) J) ∨
       (Hits (EmptyAfter H p z) J ∧ ¬R)) := by
  have f := indexFamilies hist hp hx zx
  refine ⟨fun h i hi => h i ((f i).2.1 hi), fun h i hi => h i ((f i).1 hi), ?_⟩
  intro h
  by_cases r : R
  · exact Or.inl ⟨r,fun i hi => h i ((f i).2.2 hi)⟩
  · exact Or.inr ⟨fun i hi => h i ((f i).1 hi).1,r⟩

#print axioms envelopes
end Aloha
