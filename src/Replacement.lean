import Events
/-! Change a single label, on the full timeline including noncollisions.
The support test says to avoid all idle/success slots and to hit each
old collision with at most one participant outside the origin. -/
namespace Aloha.Time
open Classical
variable {P : Type} {H O : History P} {i j s t : Nat} {a b d p z x v w : P}

def Collision (H : History P) (t : Nat) := ∃ a b, H t a ∧ H t b ∧ a ≠ b

def Thin (H : History P) (t : Nat) (p z : P) :=
  ∃ w, ∀ b, H t b → b = p ∨ b = z ∨ b = w

def Covers (O H : History P) (s : Nat) (p z d : P) :=
  ∀ ⦃t⦄, t < s → Collision O t → Thin O t p z → H t d

structure Replacement (O H : History P) (s : Nat) (p z d : P) : Prop where
  choice : d = p ∨ d = z
  agree : ∀ ⦃t a⦄, t ≤ s → a ≠ d → (H t a ↔ O t a)
  unseen : ∀ ⦃t⦄, t < s → ¬Collision O t → ¬H t d
  support : Covers O H s p z d
  hit : H s d

theorem Pair.collision (p : Pair H i a b) : Collision H i := ⟨a,b,p.left,p.right,p.ne⟩

theorem collision_or_single (a : H i x) (no : ¬Collision H i) : Single H i x := by
  intro b
  exact ⟨fun h => Classical.byContradiction fun n => no ⟨b,x,h,a,n⟩,fun e => e.symm ▸ a⟩

theorem Live.collision (l : Live O s i p z) (leg : Legal O) (lt : t < s)
    (h : O t p ∨ O t z) : Collision O t := by
  by_contra n
  have pn := l.start.1.ne
  rcases Nat.lt_trichotomy t i with x|e|y
  · rcases h with hp|hz
    · exact leg (collision_or_single hp n) x l.start.1.left
    · exact leg (collision_or_single hz n) x l.start.1.right
  · subst t
    exact n l.start.1.collision
  · rcases h with hp|hz
    · have m := collision_or_single hp n
      exact l.kept y lt ⟨by rw [m,m]; grind,p,p,fun a b => .inl ((m a).mp b)⟩
    · have m := collision_or_single hz n
      apply l.kept y lt
      exact Cuts.flip ⟨by rw [m,m]; grind,z,z,fun a b => .inl ((m a).mp b)⟩

/-- In a thin collision the old second member is mandatory throughout,
and the first is mandatory after birth. -/
theorem Live.mandatory (l : Live O s i p z) (lt : t < s)
    (col : Collision O t) (thin : Thin O t p z) : O t z ∧ (i ≤ t → O t p) := by
  obtain ⟨a,b,ha,hb,n⟩ := col
  obtain ⟨w,cover⟩ := thin
  have := cover a ha
  have := cover b hb
  have pn := l.start.1.ne
  have fz : O t z := by
    by_contra no
    have pair : Pair O t p w := by
      refine ⟨by grind,?_⟩
      intro c
      have := cover c
      grind
    rcases Nat.lt_trichotomy t i with x|e|_
    · exact l.start.2 x pair
    · subst t
      exact no l.start.1.right
    · exact no ((l.only lt pair).symm ▸ pair.right)
  refine ⟨fz,?_⟩
  intro le
  by_contra no
  have ne : i ≠ t := fun e => no (e ▸ l.start.1.left)
  apply l.kept (by omega) lt
  exact ⟨by grind,z,w,fun c h => (cover c h).resolve_left (by grind)⟩

theorem Live.disjoint (l : Live O s i p z) (m : Live O s j x v)
    (px : p ≠ x) (xz : x ≠ z) : v ≠ p ∧ v ≠ z := by
  have vp : v ≠ p := fun e => xz (l.only m.lt (e ▸ m.start.1.flip)).symm
  refine ⟨vp,?_⟩
  intro vz
  subst v
  rcases Nat.lt_trichotomy i j with ij|eq|ji
  · exact l.kept ij m.lt (m.start.1.flip.cuts l.start.1.ne.symm px).flip
  · subst j
    exact px (l.start.1.flip.unique m.start.1.flip)
  · exact m.kept ji l.lt (l.start.1.flip.cuts m.start.1.ne.symm px.symm).flip

namespace Replacement
variable (h : Replacement O H s p z d) (l : Live O s i p z)
include h l

theorem oldIdle (leg : Legal O) (lt : t < s) (n : ¬ Collision O t) :
    ∀ a, H t a ↔ O t a := by
  intro a
  by_cases e : a = d
  · have := h.unseen lt n
    have no : ¬ (O t p ∨ O t z) := fun f => n (l.collision leg lt f)
    have := h.choice
    grind
  · exact h.agree (le_of_lt lt) e

theorem origin : Pair H i p z := by
  have old := l.start.1
  have hit := h.support l.lt old.collision ⟨p,fun b hb => by
    have := (old.mem b).mp hb
    grind⟩
  refine ⟨old.ne,?_⟩
  intro b
  have := old.mem b
  have := h.choice
  have := fun e => h.agree (a := b) (le_of_lt l.lt) e
  grind

/-- The ternary outcome and the identity on success are unchanged. -/
theorem responses (leg : Legal O) (lt : t < s) :
    (Collision H t ↔ Collision O t) ∧ (∀ x, Single H t x ↔ Single O t x) ∧
    ((∀ a, ¬H t a) ↔ ∀ a, ¬O t a) := by
  by_cases col : Collision O t
  · obtain ⟨a,b,ha,hb,ab⟩ := col
    have co : Collision O t := ⟨a,b,ha,hb,ab⟩
    have new : Collision H t := by
      by_cases nd : H t d
      · by_cases eq : a = d
        · have e : b ≠ d := by grind
          exact ⟨d,b,nd,(h.agree (le_of_lt lt) e).mpr hb,e.symm⟩
        · exact ⟨a,d,(h.agree (le_of_lt lt) eq).mpr ha,nd,eq⟩
      · by_contra nc
        have no : ¬ Thin O t p z := fun f => nd (h.support lt co f)
        have ex : ∃ w, O t w ∧ w ≠ d := by
          by_cases eq : a = d
          · exact ⟨b,hb,by grind⟩
          · exact ⟨a,ha,eq⟩
        obtain ⟨w,hw,wd⟩ := ex
        have sing := collision_or_single ((h.agree (le_of_lt lt) wd).mpr hw) nc
        apply no
        refine ⟨w,?_⟩
        intro c hc
        by_cases cd : c = d
        · have := h.choice
          grind
        · exact .inr (.inr ((sing c).mp ((h.agree (le_of_lt lt) cd).mpr hc)))
    obtain ⟨x,y,hx,hy,xy⟩ := new
    refine ⟨iff_of_true ⟨x,y,hx,hy,xy⟩ co,?_,iff_of_false (fun f => f x hx) (fun f => f a ha)⟩
    intro w
    exact iff_of_false
      (fun f => xy (((f x).mp hx).trans ((f y).mp hy).symm))
      (fun f => ab (((f a).mp ha).trans ((f b).mp hb).symm))
  · have eq : H t = O t := funext fun a => propext (h.oldIdle l leg lt col a)
    unfold Collision Single
    simp only [eq,iff_self,implies_true,and_self]

omit l in
theorem thinTransfer (lt : t < s) (th : Thin H t p z) : Thin O t p z := by
  obtain ⟨w,m⟩ := th
  refine ⟨w,?_⟩
  intro a ha
  by_cases ad : a = d
  · have := h.choice
    grind
  · exact m a ((h.agree (le_of_lt lt) ad).mpr ha)

theorem noEarly (leg : Legal O) (ti : t < i) (pair : Pair H t a b)
    (mem : a = p ∨ (a = z ∧ d = p)) : False := by
  have lt := lt_trans ti l.lt
  have col := (h.responses l leg lt).1.mp pair.collision
  have thin := h.thinTransfer lt (show Thin H t p z from ⟨b,fun c hc => by
    have := (pair.mem c).mp hc
    grind⟩)
  have oldZ := (l.mandatory lt col thin).1
  have newD := h.support lt col thin
  have pn := l.start.1.ne
  have newZ : H t z := by
    by_cases e : z = d
    · exact e.symm ▸ newD
    · exact (h.agree (le_of_lt lt) e).mpr oldZ
  have mz := (pair.mem z).mp newZ
  have md := (pair.mem d).mp newD
  have ab := pair.ne
  have same : (a = p ∧ b = z) ∨ (a = z ∧ b = p) := by grind
  have only : ∀ w, O t w → w = p ∨ w = z := by
    intro w hw
    by_cases wd : w = d
    · have := h.choice
      grind
    · have := (pair.mem w).mp ((h.agree (le_of_lt lt) wd).mpr hw)
      grind
  obtain ⟨c,e,hc,he,n⟩ := col
  have := only c hc
  have := only e he
  exact l.start.2 ti (show Pair O t p z from ⟨pn,by intro w; have := only w; grind⟩)

theorem fresh (leg : Legal O) : Fresh H i p ∧ (d = p → Fresh H i z) :=
  ⟨fun _ _ lt g => h.noEarly l leg lt g (.inl rfl),
   fun e _ _ lt g => h.noEarly l leg lt g (.inr ⟨rfl,e⟩)⟩

theorem stays (leg : Legal O) (it : i < t) (lt : t < s) : ¬Cuts H t p z := by
  rintro ⟨xor,a,b,pair⟩
  have mn : H t p ∨ H t z := by grind
  have col : Collision O t := by
    by_contra n
    have eq := h.oldIdle l leg lt n
    rw [eq p,eq z] at mn
    exact n (l.collision leg lt mn)
  have th : Thin H t p z := by
    have mm : (a = p ∨ a = z) ∨ (b = p ∨ b = z) := by
      have := pair p
      have := pair z
      grind
    rcases mm with e|e
    · exact ⟨b,fun w hw => by have := pair w hw; grind⟩
    · exact ⟨a,fun w hw => by have := pair w hw; grind⟩
  have thin := h.thinTransfer lt th
  obtain ⟨oz,op⟩ := l.mandatory lt col thin
  have po := op (le_of_lt it)
  have hit := h.support lt col thin
  have hp := fun e => h.agree (a := p) (le_of_lt lt) e
  have hz := fun e => h.agree (a := z) (le_of_lt lt) e
  grind

theorem splits (leg : Legal O) (clear : ¬ Collision O s) (missP : ¬ O s p)
    (missZ : ¬ O s z) : Split H s i p z ∧ (d = p → Fresh H i z) := by
  have fr := h.fresh l leg
  refine ⟨⟨⟨l.lt,⟨h.origin l,fr.1⟩,fun _ => h.stays l leg⟩,?_⟩,fr.2⟩
  have choice := h.choice
  have hit := h.hit
  have := l.start.1.ne
  constructor
  · have := fun e => h.agree (a := p) (Nat.le_refl _) e
    have := fun e => h.agree (a := z) (Nat.le_refl _) e
    grind
  · by_cases ex : ∃ a, O s a
    · obtain ⟨a,ha⟩ := ex
      have all := collision_or_single ha clear
      refine ⟨d,a,?_⟩
      intro w hw
      by_cases e : w = d
      · exact .inl e
      · exact .inr ((all w).mp ((h.agree (Nat.le_refl _) e).mp hw))
    · refine ⟨d,d,?_⟩
      intro w hw
      by_cases e : w = d
      · exact .inl e
      · exact False.elim (ex ⟨w,(h.agree (Nat.le_refl _) e).mp hw⟩)

end Replacement
#print axioms Replacement.responses
#print axioms Replacement.splits
end Aloha.Time
