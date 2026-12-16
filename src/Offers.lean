import Events
/-! Construction of the actual reserve proposal used by a D, at the
later of two first pairs. An increased proposal needs a separate proof. -/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {i j k t u : Nat}
  {S : Finset (Ticket P)} {x v y d a b z : P}

structure DClose (H : History P) (k t : Nat) (x v d : P) : Prop where
  tr : Triple H k d x v
  mark : Mark H k t
  pair : Pair H t x v
  free : Fresh H t v
  rev : Reversible H t x

structure Offer (H : History P) (k u : Nat) (x y v d : P) : Prop where
  tr : Triple H k d x v
  lt : k < u
  openSoFar : ∀ ⦃j⦄, j < u → ¬ Internal H k j
  first : First H u x y
  discounted : Discount H k
  owner : Fresh H u v
  outV : ¬ H u v
  outD : ¬ H u d
  partner : ∃ z, Earlier H u d z ∧ ¬H u z

def Boost (H : History P) (k u : Nat) (x y v : P) :=
  Fresh H u y ∧
  ∀ ⦃l b⦄, l < u → l ≠ k → Triple H l b x v → b = y

theorem Triple.thirdExists (h : WasTriple H k) (hx : H k x) (hv : H k v)
    (n : x ≠ v) : ∃ d, Triple H k d x v := by
  obtain ⟨a,b,c,tr⟩ := h
  have := (tr.mem _).mp hx
  have := (tr.mem _).mp hv
  have := tr.ab
  have := tr.ac
  have := tr.bc
  obtain ⟨d,hd,dx,dv⟩ : ∃ d, H k d ∧ d ≠ x ∧ d ≠ v := by
    have := tr.left
    have := tr.mid
    have := tr.right
    by_cases ok : a ≠ x ∧ a ≠ v
    · exact ⟨a,tr.left,ok⟩
    by_cases ok' : b ≠ x ∧ b ≠ v
    · exact ⟨b,tr.mid,ok'⟩
    exact ⟨c,tr.right,by grind,by grind⟩
  have := (tr.mem d).mp hd
  refine ⟨d,dx,dv,n,?_⟩
  intro w
  rw [tr.mem]
  grind

theorem Triple.beforeFirst (tr : Triple H k d x v) (f : First H u x y) :
    Fresh H k x ↔ k < u := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy k u with l|e|l
    · exact l
    · subst k
      exact False.elim (tr.notPair f.1)
    · exact False.elim (h l f.1)
  · exact fun l => f.2.mono (Nat.le_of_lt l)

namespace DClose

theorem dd (h : DClose H k t x v d) : DD H t := ⟨x,v,h.pair,h.rev,h.free⟩
theorem cl (h : DClose H k t x v d) : Closes H k t := h.mark.1

theorem freeAtBirth (h : DClose H k t x v d) : Fresh H k v :=
  h.free.mono (Nat.le_of_lt h.cl.lt)

theorem discounted (h : DClose H k t x v d) :
    Discount H k ↔ Fresh H k x ∨ Fresh H k d := by
  constructor
  · rintro ⟨a,b,ha,hb,n,fa,fb⟩
    have := (h.tr.mem a).mp ha
    have := (h.tr.mem b).mp hb
    grind
  · rintro (f|f)
    · exact ⟨x,v,h.tr.mid,h.tr.right,h.tr.bc,f,h.freeAtBirth⟩
    · exact ⟨d,v,h.tr.left,h.tr.right,h.tr.ac,f,h.freeAtBirth⟩

theorem noSpecial (h : DClose H k t x v d) (leg : Legal H) (jj : SpecialDelivery H k) :
    Fresh H t d ∧ Delivered H t d := by
  obtain ⟨i,a,jh⟩ := jj
  have eq := jh.third leg h.cl h.tr h.pair
  subst a
  exact ⟨jh.single.retired leg jh.fresh t, i,jh.before h.cl,jh.single⟩

theorem mates (h : DClose H k t x v d) (live : Live H t u x y)
    (fy : Fresh H u y) (e : Earlier H t d z) :
    y ≠ d ∧ z ≠ x ∧ z ≠ y := by
  have yd : y ≠ d := by
    intro eq
    exact h.cl.first live.lt ⟨x,d,h.tr.mid,h.tr.left,eq ▸ live.start.1⟩
  obtain ⟨j,l,p⟩ := e
  have zx : z ≠ x := fun eq => yd (live.only l (eq ▸ p.flip))
  have zy : z ≠ y := fun eq => h.tr.ab.symm ((live.flip fy).only l (eq ▸ p.flip))
  exact ⟨yd,zx,zy⟩

theorem offerX (h : DClose H k t x v d) (live : Live H t u x y)
    (fy : Fresh H u y) (ku : k < u) (e : Earlier H u d z) : Offer H k u x y v d := by
  have p := live.start.1
  obtain ⟨yd,zx,zy⟩ := h.mates live fy
    (z := z) (by obtain ⟨i,l,p⟩ := e; exact ⟨i,lt_trans l live.lt,p⟩)
  have vn : v ≠ y := fun eq => h.free live.lt (eq.symm ▸ p.flip)
  have xv := h.tr.bc
  have dx := h.tr.ab
  exact ⟨h.tr,ku,fun _ l => h.cl.first (lt_trans l live.lt),live.start,
    h.discounted.mpr (.inl (live.start.2.mono (le_of_lt ku))),h.free.mono (le_of_lt live.lt),
    by rw [p.mem]; grind,by rw [p.mem]; grind,z,e,by rw [p.mem]; grind⟩

theorem offerD (h : DClose H k t x v d) (live : Live H t u x y)
    (fy : Fresh H u y) (f : First H j d z) (jt : j < t) (kj : k < j)
    (uj : u < j) : Offer H k j d z v x := by
  obtain ⟨yd,zx,zy⟩ := h.mates live fy (z := z) ⟨j,jt,f.1⟩
  have vn : v ≠ z := fun eq => h.free jt (eq.symm ▸ f.1.flip)
  have dx := h.tr.ab
  have dv := h.tr.ac
  have tr := h.tr.cycle.swap
  exact ⟨tr,kj,fun _ l => h.cl.first (lt_trans l jt),f,
    h.discounted.mpr (.inr (f.2.mono (le_of_lt kj))),h.free.mono (le_of_lt jt),
    by rw [f.1.mem]; grind,by rw [f.1.mem]; grind,
    y,⟨u,uj,live.start.1⟩,by rw [f.1.mem]; grind⟩

/-- Either order of the two first pairs is possible. The later one is
strictly after birth and raises the same owner's reserve. -/
theorem laterOffer (h : DClose H k t x v d) (disc : Discount H k)
    (fd : ¬Fresh H t d) : ∃ u a b z, u < t ∧ Offer H k u a b v z := by
  obtain ⟨u,y,live,fy⟩ := h.rev
  obtain ⟨j,z,jt,f⟩ := First.exists_before fd
  have kj : k < u ∨ k < j := by
    rcases h.discounted.mp disc with left|right
    · exact .inl ((h.tr.beforeFirst live.start).mp left)
    · exact .inr ((h.tr.cycle.swap.beforeFirst f).mp right)
  rcases Nat.lt_trichotomy j u with l|e|l
  · exact ⟨u,x,y,d,live.lt,h.offerX live fy (by omega) (z := z) ⟨j,l,f.1⟩⟩
  · subst j
    have := h.mates live fy (z := z) ⟨u,jt,f.1⟩
    have := f.1.same live.start.1
    have := h.tr.ab
    grind
  · exact ⟨j,d,z,x,jt,h.offerD live fy f jt (by omega) l⟩

theorem otherCloses (h : DClose H k t x v d) (live : Live H t u x y)
    (l : i < u) (tr : Triple H i b x v) (ne : b ≠ y) : Closes H i t := by
  refine ⟨⟨b,x,v,tr⟩,lt_trans l live.lt,⟨x,v,tr.mid,tr.right,h.pair⟩,?_⟩
  rintro j jt ⟨a,c,ha,hc,p⟩
  have av : a ≠ v := fun eq => h.free jt (eq ▸ p)
  have cv : c ≠ v := fun eq => h.free jt (eq ▸ p.flip)
  have := (tr.mem a).mp ha
  have := (tr.mem c).mp hc
  have := p.ne
  rcases (show (a = x ∧ c = b) ∨ (a = b ∧ c = x) by grind) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne (live.only jt p).symm
  · exact ne (live.only jt p.flip).symm

/-- In the absence of another closing, the enhanced proposal really is
available. No assumptions about the order of the earlier triples are made. -/
theorem increased (h : DClose H k t x v d) (only : ∀ i, Closes H i t → i = k)
    (ku : k < u) (f : First H u x y) (prior : Prior H u x y d z) :
    Offer H k u x y v d ∧ Boost H k u x y v := by
  obtain ⟨j,a,live,fy⟩ := h.rev
  obtain ⟨rfl,rfl⟩ := f.unique live.start
  refine ⟨h.offerX live fy ku prior.1,fy,?_⟩
  intro i b l ne tr
  exact Classical.byContradiction fun diff => ne (only _ (h.otherCloses live l tr diff))

end DClose

theorem reserveUnique (h : DClose H k t x v d) (g : DClose H i j a v b) :
    t = j ∧ k = i := by
  obtain ⟨rfl,_⟩ := First.unique (show First H t v x from ⟨h.pair.flip,h.free⟩)
    (show First H j v a from ⟨g.pair.flip,g.free⟩)
  exact ⟨rfl,h.dd.unique h.mark g.mark⟩

#print axioms DClose.laterOffer
#print axioms DClose.increased
#print axioms reserveUnique
end
end Aloha.Time
