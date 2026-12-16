import Replacement
import Funding
import Deletion

/-!
Input to the global accounting theorem in terms of actual query outcomes,
open original witnesses and the replacement support. Aloha.Allowed is the
same graph condition used in the two-deletion argument.
-/
namespace Aloha.Time
open Classical Price Finset
noncomputable section

variable {P : Type} {H O : History P} {C : Scene P} {q : Ticket P}
  {p z x y a v : P} {t s i h k : Nat}

def Before (O : History P) (s : Nat) : Fin s → P → Prop := fun j => O j.val

structure OldWitness (O : History P) (s h : Nat) (p x y : P) : Prop where
  old : h < s
  tr : Triple O h p x y
  last : ∀ ⦃j⦄, h < j → j < s → ¬Triple O j p x y
  intact : ∀ ⦃j⦄, j < s → ¬Internal O h j

theorem OldWitness.noMate (w : OldWitness O s h p x y) (l : Live O s i p z) :
    ¬O h z := fun a => w.intact l.lt ⟨p,z,w.tr.left,a,l.start.1⟩

theorem OldWitness.profile (w : OldWitness O s h p x y) (l : Live O s i p z) :
    Exchange.LastWitness (Base O s p z x y) (Col O p) (Col O z) h := by
  have n := w.noMate l
  have xp := w.tr.ab
  have yp := w.tr.ac
  have zx : x ≠ z := fun e => n (e ▸ w.tr.mid)
  have zy : y ≠ z := fun e => n (e ▸ w.tr.right)
  refine ⟨⟨⟨w.old,?_⟩,w.tr.left,n⟩,?_⟩
  · intro a
    rw [w.tr.mem]
    grind
  · rintro j lt ⟨⟨js,b⟩,jp,jz⟩
    change O j p at jp
    change ¬ O j z at jz
    apply w.last lt js
    refine ⟨xp,yp,w.tr.bc,?_⟩
    intro a
    have := b a
    grind

theorem OldWitness.outside (w : OldWitness O s h p x y) (l : Live O s i p z)
    (clear : ¬ Collision O s) (allowed : Aloha.Allowed (Before O s) (O s) p z) :
    ¬O s y := by
  intro hit
  have n := w.noMate l
  have zx : x ≠ z := fun e => n (e ▸ w.tr.mid)
  have zy : y ≠ z := fun e => n (e ▸ w.tr.right)
  let j : Fin s := ⟨h,w.old⟩
  have bad : Aloha.Defect (Before O s) (O s) p z j := by
    refine ⟨⟨x,y,⟨w.tr.mid,w.tr.ab.symm,zx⟩,⟨w.tr.right,w.tr.ac.symm,zy⟩,w.tr.bc⟩,?_⟩
    rintro ⟨a,b,⟨ha,ma,ap⟩,⟨hb,mb,bp⟩,ab⟩
    have := (w.tr.mem a).mp ha
    have := (w.tr.mem b).mp hb
    grind
  rcases allowed with no|⟨b,d,hb,⟨db,idx,pair⟩,nd,common⟩
  · exact no j bad
  · obtain ⟨hd,dp⟩ := common j bad
    have := (w.tr.mem d).mp hd
    have by' := (collision_or_single hit clear b).mp hb
    have dx : d = x := by grind
    exact w.intact idx.isLt ⟨d,b,hd,by rw [by']; exact w.tr.right,db,pair⟩

/-- Labelled version of the three-way rule. The inverse sample is fixed
only after a choice of d is made. -/
def Selection (O : History P) (D : Nat → Prop) (s : Nat) (p z x y : P)
    (h k : Nat) (d r m : P) :=
  (D h ∧ d = p ∧ k = h ∧ r = p ∧ m = z) ∨
  (¬D h ∧ d = z ∧ k = h ∧ r = p ∧ m = z ∧
     ∀ t, h < t → ¬Exchange.PairAt (Base O s p z x y) (Col O p) D t) ∨
  (¬D h ∧ d = p ∧ h < k ∧ r = z ∧ m = p ∧
     Exchange.PairAt (Base O s p z x y) (Col O p) D k ∧
     ∀ t, k < t → ¬Exchange.PairAt (Base O s p z x y) (Col O p) D t)

theorem selectionExists (O : History P) (D : Nat → Prop) (s : Nat) (p z x y : P) (h : Nat) :
    ∃ k d r m, Selection O D s p z x y h k d r m := by
  have lim : ∃ n, ∀ t, Base O s p z x y t → t ≤ n :=
    ⟨s,fun _ b => le_of_lt b.1⟩
  obtain ⟨k,_,rule⟩ := Exchange.assign lim (Col O p) (Col O z) D h
  rcases rule with ⟨e,eq,_⟩|⟨e,eq,_,u⟩|⟨e,l,_,q,u⟩
  · exact ⟨k,p,p,z,.inl ⟨e,rfl,eq,rfl,rfl⟩⟩
  · exact ⟨k,z,p,z,.inr (.inl ⟨e,rfl,eq,rfl,rfl,u⟩)⟩
  · exact ⟨k,p,z,p,.inr (.inr ⟨e,rfl,l,rfl,rfl,q,u⟩)⟩

/-- These assumptions refer to the preimage, the chosen forward rule and
the single replacement. In particular no condition on marks, future pairs,
table entries, redirections or multiplicities occurs here. -/
structure Incidence (C : Scene P) (q : Ticket P) : Prop where
  legal : Legal (Orig C q)
  clear : ¬Collision (Orig C q) q.s
  src : Live (Orig C q) q.s q.i q.p q.z
  tgt : Live (Orig C q) q.s q.j q.x q.v
  vp : Vertex C q q.p
  vx : Vertex C q q.x
  allowed : Aloha.Allowed (Before (Orig C q) q.s) (Orig C q q.s) q.p q.z
  absent : ¬Orig C q q.s q.p ∧ ¬Orig C q q.s q.z ∧
           ¬Orig C q q.s q.x ∧ ¬Orig C q q.s q.v
  witness : OldWitness (Orig C q) q.s q.h q.p q.x q.y
  route : Selection (Orig C q) (D C q) q.s q.p q.z q.x q.y q.h q.k q.d q.r q.m
  change : Replacement (Orig C q) C.now q.s q.p q.z q.d

theorem Incidence.valid (a : Incidence C q) : Good C q ∧ MatchingSingles C q := by
  have w := a.witness
  have n := w.noMate a.src
  have xz : q.x ≠ q.z := fun e => n (e ▸ w.tr.mid)
  have yz : q.y ≠ q.z := fun e => n (e ▸ w.tr.right)
  have v := a.src.disjoint a.tgt w.tr.ab xz
  have neq : q.x ≠ q.d ∧ q.y ≠ q.d ∧ q.v ≠ q.d := by
    have := w.tr.ab
    have := w.tr.ac
    have := a.change.choice
    grind
  obtain ⟨mp,mz,mx,mv⟩ := a.absent
  obtain ⟨split,fr⟩ := a.change.splits a.src a.legal a.clear mp mz
  have g : Split C.now q.s q.i q.r q.m := by
    rcases a.route with ⟨_,_,_,r,m⟩|⟨_,_,_,r,m,_⟩|⟨_,e,_,r,m,_⟩
    · rw [r,m]; exact split
    · rw [r,m]; exact split
    · rw [r,m]; exact split.flip (fr e)
  have same := fun {t} (l : t < q.s) => a.change.responses a.src a.legal l
  refine ⟨⟨a.src,a.tgt,a.vx,a.vp,w.tr.bc,v.1,v.2,?_,w.profile a.src,a.route,
    fun _ _ lt => a.change.agree (le_of_lt lt),fun _ _ _ l p => (same l).1.mp p.collision,
    g,fr,a.change.hit,?_,?_,?_⟩,fun _ lt => ((same lt).2.1 q.x).mp⟩
  · rintro ⟨t,lt,p⟩
    exact w.intact lt ⟨q.x,q.y,w.tr.mid,w.tr.right,p⟩
  · exact fun h => mx ((a.change.agree (le_refl _) neq.1).mp h)
  · exact fun h => w.outside a.src a.clear a.allowed
      ((a.change.agree (le_refl _) neq.2.1).mp h)
  · exact fun h => mv ((a.change.agree (le_refl _) neq.2.2).mp h)

theorem exchangeFunding [Fintype P] {T : Nat} {A : Nat → ℝ}
    (leg : Legal C.now) (S : Finset (Ticket P)) (w : Nat → ℝ)
    (inc : ∀ q ∈ S, Incidence C q) (lim : ∀ q ∈ S, q.s < T)
    (en : ∀ k ∈ slots C.now T, Entry C.now A T k (w k)) :
    (∑ q ∈ S, amount (price C q)) +
      (∑ k ∈ slots C.now T, (specialFee C.now k + soloFee C.now k + w k)) ≤
    (∑ k ∈ slots C.now T, allocation C.now A k) +
      (∑ t ∈ range T, ∑ v, increase C.now A t v) :=
  funding leg S w (fun q h => (inc q h).valid.1) lim (fun q h => (inc q h).valid.2) en

#print axioms selectionExists
#print axioms Incidence.valid
#print axioms exchangeFunding
end
end Aloha.Time
