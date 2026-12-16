import History
import Switch
/-!
A fixed simultaneous choice of inverse samples. We identify the
discarded point with its replacement by giving both the label d. Histories
before the split may therefore differ in exactly one column. The original
incidences at the same split and d all see the same inverse sample.
-/
namespace Aloha.Time
open Aloha.Exchange (Witness LastWitness Rule PairAt TripleAt)
variable {P : Type}

structure Scene (P : Type) where
  now : History P
  old : Nat → P → History P
  vertex : Nat → P → P → Prop

@[ext] structure Ticket (P : Type) where
  s : Nat -- split time
  i : Nat -- source origin
  p : P -- original source
  z : P -- original source's mate
  d : P -- inserted label
  x : P -- target
  y : P -- third outside point
  j : Nat -- target origin
  v : P -- target's old mate
  h : Nat -- last witness
  k : Nat -- primary slot
  r : P -- directing first member on primary
  m : P -- its mate

def Base (O : History P) (s : Nat) (p z x y : P) (t : Nat) :=
  t < s ∧ ∀ a, (O t a ∧ a ≠ p ∧ a ≠ z) ↔ a = x ∨ a = y

def Col (H : History P) (a : P) : Nat → Prop := fun i => H i a

variable (C : Scene P) (q : Ticket P)
abbrev Orig := C.old q.s q.d
abbrev Vertex := C.vertex q.s q.d
abbrev B := Base (Orig C q) q.s q.p q.z q.x q.y
abbrev D := Col C.now q.d

/-- All three branches fix the roles of the actual labels, including
the case where old membership profiles of two labels happen to coincide. -/
def Route :=
  (D C q q.h ∧ q.d = q.p ∧ q.k = q.h ∧ q.r = q.p ∧ q.m = q.z) ∨
  (¬D C q q.h ∧ q.d = q.z ∧ q.k = q.h ∧ q.r = q.p ∧ q.m = q.z ∧
     ∀ t, q.h < t → ¬PairAt (B C q) (Col (Orig C q) q.p) (D C q) t) ∨
  (¬D C q q.h ∧ q.d = q.p ∧ q.h < q.k ∧ q.r = q.z ∧ q.m = q.p ∧
     PairAt (B C q) (Col (Orig C q) q.p) (D C q) q.k ∧
     ∀ t, q.k < t → ¬PairAt (B C q) (Col (Orig C q) q.p) (D C q) t)

/-- Assumptions on a primary incidence. In particular no restriction is
imposed on the changed continuation at times strictly after s. -/
structure Good : Prop where
  src : Live (Orig C q) q.s q.i q.p q.z
  tgt : Live (Orig C q) q.s q.j q.x q.v
  vx : Vertex C q q.x
  vp : Vertex C q q.p
  xy : q.x ≠ q.y
  vp' : q.v ≠ q.p
  vz : q.v ≠ q.z
  noXY : ¬ Earlier (Orig C q) q.s q.x q.y
  witness : LastWitness (B C q) (Col (Orig C q) q.p) (Col (Orig C q) q.z) q.h
  route : Route C q
  agree : ∀ ⦃t a⦄, t < q.s → a ≠ q.d → (C.now t a ↔ Orig C q t a)
  collision : ∀ ⦃t a b⦄, t < q.s → Pair C.now t a b →
    ∃ c e, Orig C q t c ∧ Orig C q t e ∧ c ≠ e
  split : Split C.now q.s q.i q.r q.m
  both : q.d = q.p → Fresh C.now q.i q.z
  hit : C.now q.s q.d
  missX : ¬ C.now q.s q.x
  missY : ¬ C.now q.s q.y
  missV : ¬ C.now q.s q.v

variable {C q} {t u : Nat} {a b x y : P}

theorem Base.comm {O : History P} {s : Nat} :
    Base O s a b x y = Base O s b a x y := by
  funext i
  apply propext
  unfold Base
  simp only [and_comm (a := _ ≠ a) (b := _ ≠ b)]

namespace Good

theorem roles (g : Good C q) :
    (q.r = q.p ∧ q.m = q.z) ∨ (q.r = q.z ∧ q.m = q.p) := by
  have := g.route
  unfold Route at this
  grind

theorem inserted (g : Good C q) : q.d = q.p ∨ q.d = q.z := by
  have := g.route
  unfold Route at this
  grind

theorem inside (g : Good C q) : q.d = q.r ∨ q.d = q.m := by
  have := g.roles
  have := g.inserted
  grind

theorem baseOld (g : Good C q) : B C q q.h := g.witness.1.1

theorem outs (g : Good C q) :
    q.x ≠ q.p ∧ q.x ≠ q.z ∧ q.y ≠ q.p ∧ q.y ≠ q.z := by
  have x := (g.baseOld.2 q.x).mpr (.inl rfl)
  have y := (g.baseOld.2 q.y).mpr (.inr rfl)
  exact ⟨x.2.1,x.2.2,y.2⟩

theorem distinct (g : Good C q) :
    q.x ≠ q.r ∧ q.x ≠ q.m ∧ q.y ≠ q.r ∧ q.y ≠ q.m ∧
    q.x ≠ q.d ∧ q.y ≠ q.d ∧ q.v ≠ q.d ∧ q.v ≠ q.y := by
  have := g.outs
  have := g.roles
  have := g.inserted
  have := g.vp'
  have := g.vz
  have vy : q.v ≠ q.y := fun eq => g.noXY ⟨q.j,g.tgt.lt,eq ▸ g.tgt.start.1⟩
  grind

theorem switched (g : Good C q) (ne : q.k ≠ q.h) :
    q.m = q.d ∧ q.d = q.p ∧ q.r = q.z := by
  have := g.route
  unfold Route at this
  grind

theorem openXY (g : Good C q) : ∀ i, B C q i →
    Col (Orig C q) q.p i ∨ Col (Orig C q) q.z i := by
  intro i h
  by_cases a : Orig C q i q.p
  · exact .inl a
  by_cases b : Orig C q i q.z
  · exact .inr b
  refine False.elim (g.noXY ⟨i,h.1,g.xy,?_⟩)
  intro w
  rw [← h.2 w]
  grind

theorem oldPairD (g : Good C q) (lt : t < q.s) (p : Pair C.now t q.d a) :
    Pair (Orig C q) t q.d a := by
  obtain ⟨c,e,hc,he,ne⟩ := g.collision lt p
  have cover : ∀ w, Orig C q t w → w = q.d ∨ w = a := by
    intro w h
    by_cases w' : w = q.d
    · exact .inl w'
    exact (p.mem w).mp ((g.agree lt w').mpr h)
  have := cover c hc
  have := cover e he
  refine ⟨p.ne,fun w => ⟨cover w,?_⟩⟩
  grind

theorem freshD (g : Good C q) (f : Fresh (Orig C q) q.i q.d) : Fresh C.now q.i q.d :=
  fun _ _ l h => f l (g.oldPairD (Nat.lt_trans l g.src.lt) h)

theorem spentD (g : Good C q) : Spent C.now q.s q.d := by
  rcases g.inside with e|e
  · exact e.symm ▸ g.split.spent
  · exact e.symm ▸ g.split.mateSpent

theorem older (g : Good C q) (h : ¬Fresh C.now q.i q.d) :
    q.d = q.z ∧ q.r = q.p ∧ ¬Fresh (Orig C q) q.i q.z := by
  have ne : q.d ≠ q.p := fun e => h (g.freshD (e.symm ▸ g.src.start.2))
  have dz := g.inserted.resolve_left ne
  have := g.roles
  have nz : q.r ≠ q.d := fun e => h (e ▸ g.split.start.2)
  exact ⟨dz,by grind,fun f => h (g.freshD (dz.symm ▸ f))⟩

theorem rule (g : Good C q) :
    ∃ a, a ≠ q.d ∧ (a = q.p ∨ a = q.z) ∧
      Rule (B C q) (Col (Orig C q) q.p) (Col (Orig C q) q.z)
        (D C q) q.h q.k (Col (Orig C q) a) := by
  have := g.src.start.1.ne
  rcases g.route with ⟨h,e,l,_⟩|⟨h,e,l,_,_,n⟩|⟨h,e,l,_,_,a,n⟩
  · exact ⟨q.z,by grind,.inr rfl,.inl ⟨h,l,rfl⟩⟩
  · exact ⟨q.p,by grind,.inl rfl,.inr (.inl ⟨h,l,rfl,n⟩)⟩
  · exact ⟨q.z,by grind,.inr rfl,.inr (.inr ⟨h,l,rfl,a,n⟩)⟩

theorem recoverPair (g : Good C q) (lt : t < q.s) (p : Pair C.now t q.x q.y)
    (ad : a ≠ q.d) (ao : a = q.p ∨ a = q.z) :
    PairAt (B C q) (Col (Orig C q) a) (D C q) t := by
  obtain ⟨xp,xz,yp,yz⟩ := g.outs
  have := g.inserted
  refine ⟨⟨lt,?_⟩,?_,?_⟩
  · intro w
    have := fun e => g.agree (a := w) lt e
    have := p.mem w
    grind
  · change ¬Orig C q t a
    rw [← g.agree lt ad,p.mem]
    grind
  · change ¬C.now t q.d
    rw [p.mem]
    grind

theorem restorePair (g : Good C q) (ad : a ≠ q.d) (ao : a = q.p ∨ a = q.z)
    (p : PairAt (B C q) (Col (Orig C q) a) (D C q) t) : Pair C.now t q.x q.y := by
  obtain ⟨⟨lt,h⟩,pa,pd⟩ := p
  have := g.inserted
  have := g.outs
  change ¬Orig C q t a at pa
  change ¬C.now t q.d at pd
  refine ⟨g.xy,?_⟩
  intro w
  have := h w
  have := fun e => g.agree (a := w) lt e
  grind

theorem primaryBase (g : Good C q) : B C q q.k := by
  obtain ⟨a,_,_,rule⟩ := g.rule
  exact (Exchange.primary g.openXY g.witness rule).1.1

theorem primaryTriple (g : Good C q) : Triple C.now q.k q.r q.x q.y := by
  obtain ⟨xr,_,yr,_⟩ := g.distinct
  have lt := g.primaryBase.1
  have ne := g.src.start.1.ne
  have old := g.witness.1
  have io := g.inserted
  have mem : C.now q.k q.r ∧ ¬C.now q.k q.m := by
    rcases g.route with ⟨h,e,l,r,m⟩|⟨h,e,l,r,m,_⟩|⟨_,e,_,r,m,⟨b,nz,h⟩,_⟩
    · rw [r,m,← e,l]
      exact ⟨h,fun y => old.2.2 ((g.agree old.1.1 (by grind)).mp y)⟩
    · rw [r,m,← e,l]
      exact ⟨(g.agree old.1.1 (by grind)).mpr old.2.1,h⟩
    · rw [r,m,← e]
      exact ⟨(g.agree lt (by grind)).mpr ((g.openXY q.k b).resolve_left nz), h⟩
  refine ⟨xr.symm,yr.symm,g.xy,?_⟩
  intro w
  have := g.primaryBase.2 w
  have := fun e => g.agree (a := w) lt e
  have := g.roles
  have := g.outs
  grind

theorem noLaterXY (g : Good C q) (l : q.k < t) (u : t < q.s) :
    ¬ Pair C.now t q.x q.y := by
  obtain ⟨a,ad,ao,rule⟩ := g.rule
  exact fun p => (Exchange.primary g.openXY g.witness rule).2.1 t l
    (g.recoverPair u p ad ao)

theorem switchClosed (g : Good C q) (ne : q.k ≠ q.h) : Closed C.now q.k := by
  obtain ⟨a,ad,ao,rule⟩ := g.rule
  obtain ⟨t,l,p⟩ := ((Exchange.primary g.openXY g.witness rule).2.2 ne).2
  exact ⟨t,l,q.x,q.y,g.primaryTriple.mid,g.primaryTriple.right,g.restorePair ad ao p⟩

theorem safe (g : Good C q) : SafeTo C.now q.k q.s := by
  have tr := g.primaryTriple
  refine ⟨g.primaryBase.1,?_⟩
  rintro t l u ⟨a,b,ha,hb,p⟩
  have ma := (tr.mem a).mp ha
  have mb := (tr.mem b).mp hb
  have ne := p.ne
  have u' : t < q.s := by
    have := g.missX
    have := g.missY
    have := p.left
    have := p.right
    grind
  have mr : ∀ w, C.now q.k w → q.m ≠ w := by
    intro w h
    have := (tr.mem w).mp h
    have := g.distinct
    have := g.split.start.1.ne
    grind
  have ar : a ≠ q.r := fun e => mr b hb (g.split.only u' (e ▸ p))
  have br : b ≠ q.r := fun e => mr a ha (g.split.only u' (e ▸ p.flip))
  apply g.noLaterXY l u'
  rcases (show (a = q.x ∧ b = q.y) ∨ (a = q.y ∧ b = q.x) by grind) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact p.flip

theorem outsideClose (g : Good C q) (m : Mark C.now q.k t) :
    Pair C.now t q.x q.y :=
  g.primaryTriple.outsiders m.1 (fun _ => m.excludes g.safe g.split.spent)

end Good
end Aloha.Time
