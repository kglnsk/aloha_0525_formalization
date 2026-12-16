import ColumnMove

/-! Each selected change yields the hypotheses used by the temporal
ledger, and the changed population remains in the same public prefix. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}

variable {g : A.Arrow} {d : P} {u : K} {N : History P}

theorem Arrow.split (a : A.Valid) (endq : A.tape.Ends t)
    (h : g ∈ A.batch d u) (e : A.Moved N d u) :
    Split N t (A.org g.p) g.source g.z := by
  obtain ⟨p,z,_⟩ := g.outside a
  exact ((Arrow.replace a h e).splits (g.p.property.1.live a) (a.legal endq)
    g.clear p z).1

theorem Arrow.incidence (a : A.Valid) (endq : A.tape.Ends t)
    (h : g ∈ A.batch d u) {C : Scene P} (e : A.Moved C.now d u)
    (l : C.old t d = A.H) (r : C.vertex t d = A.present) :
    Incidence C (g.ticket u) := by
  have q := (mem_batch.mp h).2
  have o : Orig C (g.ticket u) = A.H := by rw [← q] at l; exact l
  have v : Time.Vertex C (g.ticket u) = A.present := by rw [← q] at r; exact r
  have k : Time.D C (g.ticket u) = Col C.now d := by rw [Time.D,q]
  obtain ⟨mp,mz,mx,mv,_⟩ := g.outside a
  constructor
  · rw [o]; exact a.legal endq
  · rw [o]; exact g.clear
  · rw [o]; exact g.p.property.1.live a
  · rw [o]; exact g.x.property.1.live a
  · rw [v]; exact ⟨g.p,rfl⟩
  · rw [v]; exact ⟨g.x,rfl⟩
  · rw [o]; exact g.p.property.1.allowed a g.p.property.2
  · rw [o]; exact ⟨mp,mz,mx,mv⟩
  · rw [o]; exact g.old a
  · rw [o,k]
    exact (g.select u).agrees g.h.val.isLt (fun i j => (e.at_new j.le).symm)
  rw [o,q]
  exact Arrow.replace a h e

theorem Arrow.responses (a : A.Valid) (endq : A.tape.Ends t) (h : g ∈ A.batch d u)
    (e : A.Moved N d u) {j : ℕ} (f : j < t) :
    (Collision N j ↔ Collision A.H j) ∧ (∀ x, Single N j x ↔ Single A.H j x) ∧
    ((∀ x, ¬N j x) ↔ ∀ x, ¬A.H j x) :=
  (Arrow.replace a h e).responses (g.p.property.1.live a) (a.legal endq) f

theorem Arrow.same_public {J I : Type} {W : Reference.Word K J I} (p : A.tape.Represents t W)
    (a : A.Valid) (endq : A.tape.Ends t) (h : g ∈ A.batch d u) (w : W.TrueWord A.z) :
    W.TrueWord (A.replace d u).z := by
  have k : A.tape.pending t (A.loc d) := A.tape.memU.mp (mem_inter.mp
    (by rw [← (mem_batch.mp h).2]; exact g.old_mem u : A.loc d ∈ g.oldSet)).2
  have n : A.tape.pending t u :=
    a.1.queried (mem_inter.mp (mem_batch.mp h).1).2 (Nat.lt_succ_self _)
  have f : A.tape.collisions t (A.replace d u).z := by
    intro j seen
    rw [Frame.z,Tape.count_history,← collision_arity]
    exact (Arrow.responses a endq h (A.moving d u) seen.1).1.mpr
      ((a.2.1.busy_iff seen.1).mp seen.2)
  rw [replace_cloud] at f ⊢
  rw [Frame.z,← cloud_cons A.loc (mem_univ d)] at w
  exact p.move k n w f

#print axioms Arrow.incidence
#print axioms Arrow.same_public
end
end Aloha.Frame
