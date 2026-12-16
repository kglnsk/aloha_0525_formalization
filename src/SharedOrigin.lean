import ActualTicket

/-! All proposed inverse moves at a fixed split and label share the
same origin and the same multiset after erasing its two occurrences. -/
namespace Aloha
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P K : Type} {t : ℕ}

namespace Time
theorem Live.overlap {H : History P} {i j : ℕ} {a b x y d : P}
    (l : Live H t i a b) (r : Live H t j x y)
    (u : d = a ∨ d = b) (v : d = x ∨ d = y) :
    i = j ∧ Same a b x y := by
  by_cases f : a = x
  · subst x
    obtain ⟨e,q⟩ := l.start.unique r.start
    exact ⟨e,.inl ⟨rfl,q⟩⟩
  have g : x = b := by
    by_contra n
    obtain ⟨h,k⟩ := l.disjoint r f n
    grind
  subst x
  have z : a = y := (r.only l.lt l.start.1.flip).symm
  subst y
  refine ⟨?_,.inr ⟨rfl,rfl⟩⟩
  exact le_antisymm (le_of_not_gt (fun e => l.start.2 e r.start.1.flip))
    (le_of_not_gt (fun e => r.start.2 e l.start.1.flip))
end Time

namespace Frame
variable {A : Frame P K t} [Fintype K] [Fintype P]
  {d : P} {u v : K}

omit [Fintype K] in
theorem replace_rest {q : Role P t} (e : d = q.a ∨ d = q.b) :
    (A.replace d u).rest q = A.rest q := by
  apply Multiset.map_congr rfl
  intro x h
  have n : x ≠ d := by
    have := (mem_erase.mp h).1
    have := (mem_erase.mp (mem_erase.mp h).2).1
    grind
  exact Function.update_of_ne n _ _

omit [Fintype K] in
theorem rest_same {q r : Role P t} (e : Same q.a q.b r.a r.b) : A.rest q = A.rest r := by
  unfold rest
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,others_swap]

variable {g : (A.replace d u).Arrow} {f : (A.replace d v).Arrow}

theorem shared_origin (endq : A.tape.Ends t)
    (a : (A.replace d u).Valid) (g' : g ∈ (A.replace d u).batch d (A.loc d))
    (b : (A.replace d v).Valid) (f' : f ∈ (A.replace d v).batch d (A.loc d)) :
    g.p.val.i = f.p.val.i ∧ (A.replace d u).rest g.p = (A.replace d v).rest f.p := by
  have l := Arrow.split a endq g' (A.replaced _ _ (Through.refl _ _))
  have r := Arrow.split b endq f' (A.replaced _ _ (Through.refl _ _))
  have x : d = g.source ∨ d = g.z := by
    have h := g.choice (A.loc d)
    rw [(mem_batch.mp g').2] at h
    exact h
  have y : d = f.source ∨ d = f.z := by
    have h := f.choice (A.loc d)
    rw [(mem_batch.mp f').2] at h
    exact h
  obtain ⟨e,k⟩ := l.toLive.overlap r.toLive x y
  exact ⟨Fin.ext e,(replace_rest x).trans ((rest_same k).trans (replace_rest y).symm)⟩

theorem shared_measure (endq : A.tape.Ends t)
    (a : (A.replace d u).Valid) (g' : g ∈ (A.replace d u).batch d (A.loc d))
    (b : (A.replace d v).Valid) (f' : f ∈ (A.replace d v).batch d (A.loc d)) :
    g.oldSet = f.oldSet ∧ g.denom = f.denom ∧ v ∈ g.oldSet := by
  obtain ⟨e,k⟩ := shared_origin endq a g' b f'
  have s : g.oldSet = f.oldSet := by
    unfold Arrow.oldSet org
    rw [e,k]
    rfl
  refine ⟨s,?_,?_⟩
  · change ((A.tape.slice t g.p.val.i A.wn ((A.replace d u).rest g.p)).R +
      (A.tape.slice t g.p.val.i A.wn ((A.replace d u).rest g.p)).l) =
      ((A.tape.slice t f.p.val.i A.wn ((A.replace d v).rest f.p)).R +
      (A.tape.slice t f.p.val.i A.wn ((A.replace d v).rest f.p)).l)
    rw [e,k]
  have h := f.old_mem (A.loc d)
  rw [(mem_batch.mp f').2,replace_at] at h
  exact s.symm ▸ h

#print axioms shared_measure
end Frame
end
end Aloha
