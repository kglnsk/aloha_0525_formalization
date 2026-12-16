import Outgoing

/-! A coordinate change only needs to agree up to the query under
consideration. No future branch of the public tree is prescribed. -/
namespace Aloha
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P K : Type} {t : ℕ}

namespace Time
def Through (H N : History P) (t : ℕ) := ∀ i, i ≤ t → H i = N i

theorem Through.refl (H : History P) (t : ℕ) : Through H H t := fun _ _ => rfl

theorem Selection.agrees {O : History P} {D E : ℕ → Prop} {p z x y d r m : P} {h k : ℕ}
    (a : Selection O D t p z x y h k d r m) (l : h < t) (e : ∀ i, i < t → (D i ↔ E i)) :
    Selection O E t p z x y h k d r m := by
  have b (j : ℕ) : Exchange.PairAt (Base O t p z x y) (Col O p) D j ↔
      Exchange.PairAt (Base O t p z x y) (Col O p) E j := by
    refine ⟨fun ⟨q,f,u⟩ => ⟨q,f,?_⟩,fun ⟨q,f,u⟩ => ⟨q,f,?_⟩⟩
    · exact mt (e j q.1).mpr u
    exact mt (e j q.1).mp u
  simpa only [Selection,b,e h l] using a
end Time

namespace Tape
def Ends (D : Tape K) (t : ℕ) := ∀ i, t < i → D.ask i = ∅
end Tape

namespace Frame
variable {A : Frame P K t} {d : P} {u : K} {N : History P}

def replace (A : Frame P K t) (d : P) (u : K) : Frame P K t :=
  {A with loc := Function.update A.loc d u}

structure Moved (A : Frame P K t) (N : History P) (d : P) (v : K) : Prop where
  agree : ∀ ⦃j x⦄, j ≤ t → x ≠ d → (N j x ↔ A.H j x)
  at_new : ∀ ⦃j⦄, j ≤ t → (N j d ↔ v ∈ A.tape.ask j)

theorem replaced (A : Frame P K t) (d : P) (u : K) (e : Through N A.H t) :
    (A.replace d u).Moved N d (A.loc d) where
  agree := by
    intro j x l n
    rw [e j l]
    simp [H,Tape.history,replace,n]
  at_new := by intro j l; rw [e j l]; rfl

theorem moving (A : Frame P K t) (d : P) (u : K) :
    A.Moved (A.replace d u).H d u where
  agree := by
    intro j x _ n
    simp [H,Tape.history,replace,n]
  at_new := by
    intro j _
    simp [H,Tape.history,replace]

@[simp] theorem replace_at (A : Frame P K t) (d : P) (u : K) : (A.replace d u).loc d = u :=
  by simp [replace]

@[simp] theorem replace_back (A : Frame P K t) (d : P) (u : K) :
    (A.replace d u).replace d (A.loc d) = A := by simp [replace]

theorem replace_cloud (A : Frame P K t) [Fintype P] (d : P) (u : K) :
    (A.replace d u).z = u ::ₘ cloud (univ.erase d) A.loc := by
  rw [z,← cloud_cons _ (mem_univ d),replace_at]
  congr 1
  apply Multiset.map_congr rfl
  intro x h
  exact Function.update_of_ne (mem_erase.mp h).1 _ _

variable [Fintype K] [Fintype P]

theorem Valid.legal (a : A.Valid) (endq : A.tape.Ends t) : Legal A.H := by
  intro j x q i l h
  by_cases r : i ≤ t
  · exact disjoint_left.mp (a.1 l (Nat.lt_succ_of_le r)
      ((a.2.1.clear_iff (l.trans_le r) q.hit).mpr q)) q.hit h
  exact notMem_empty _ (endq i (lt_of_not_ge r) ▸ (show A.loc x ∈ A.tape.ask i from h))

variable {g : A.Arrow}

theorem Arrow.clear (g : A.Arrow) : ¬Collision A.H t := by
  have k := g.p.property.1.small
  rw [collision_arity]
  omega

theorem Arrow.replace (a : A.Valid) (h : g ∈ A.batch d u) (e : A.Moved N d u) :
    Replacement A.H N t g.source g.z d := by
  obtain ⟨b,r⟩ := mem_batch.mp h
  obtain ⟨s,w⟩ := mem_inter.mp b
  have f : A.tape.pending t u := a.1.queried w (Nat.lt_succ_self _)
  refine ⟨by rw [← r]; exact g.choice u,e.agree,?_,?_,(e.at_new (le_refl _)).mpr w⟩
  · intro j l c hit
    exact f j l (mt (a.2.1.busy_iff l).mp c) ((e.at_new l.le).mp hit)
  intro j l c thin
  apply (e.at_new l.le).mpr
  apply A.tape.mem_S.mp s j ⟨l,(a.2.1.busy_iff l).mpr c⟩
  by_contra! n
  obtain ⟨x,y,⟨hx,xp,xz⟩,⟨hy,yp,yz⟩,xy⟩ := A.residual_two.mp (show 2 ≤
    Poisson.count (A.tape.ask j) (A.rest g.p) from n)
  obtain ⟨v,q⟩ := thin
  have ex := ((q x hx).resolve_left xp).resolve_left xz
  have ey := ((q y hy).resolve_left yp).resolve_left yz
  exact xy (ex.trans ey.symm)

#print axioms Arrow.replace
#print axioms replace_cloud
end Frame
end
end Aloha
