import OppositeWitness

/-! The three branches select one discarded label for every new
location. A ticket remembers the ordered incidence, even when some
packet locations are equal. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}

namespace Arrow
variable (g : A.Arrow)

def hits (_g : A.Arrow) (u : K) (j : ℕ) := u ∈ A.tape.ask j

theorem choose_route (u : K) :
    ∃ e : ℕ × P × P × P, Selection A.H (g.hits u) t g.source g.z g.target g.y
        g.slot e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  obtain ⟨k,d,r,m,h⟩ := selectionExists A.H (g.hits u) t g.source g.z g.target g.y g.slot
  exact ⟨(k,d,r,m),h⟩

def ticket (u : K) : Ticket P :=
  let e := (g.choose_route u).choose
  ⟨t,A.org g.p,g.source,g.z,e.2.1,g.target,g.y,A.org g.x,g.v,g.slot,e.1,e.2.2.1,e.2.2.2⟩

theorem select (u : K) :
    Selection A.H (g.hits u) t g.source g.z g.target g.y g.slot (g.ticket u).k
      (g.ticket u).d (g.ticket u).r (g.ticket u).m := (g.choose_route u).choose_spec

theorem choice (u : K) : (g.ticket u).d = g.source ∨ (g.ticket u).d = g.z := by
  rcases g.select u with h|h|h
  · exact .inl h.2.1
  · exact .inr h.2.1
  exact .inl h.2.1

theorem ticket_inj (a : A.Valid) (u : K) : Function.Injective (fun g : A.Arrow => g.ticket u) := by
  intro b c h
  exact Arrow.ext (Subtype.ext (Fin.ext (congrArg Ticket.h h)))
    (source_inj a (congrArg Ticket.p h)) (source_inj a (congrArg Ticket.x h))

theorem ticket_price {C : Scene P} {u : K} {d : P} (e : (g.ticket u).d = d)
    (l : C.old t d = A.H) (r : C.vertex t d = A.present) :
    Time.price C (g.ticket u) = g.units := by
  have x : Orig C (g.ticket u) = A.H := by rw [← e] at l; exact l
  have y : Time.Vertex C (g.ticket u) = A.present := by rw [← e] at r; exact r
  simp only [Time.price,Reduced,Time.B,x,y]
  by_cases h : Fresh A.H (A.org g.p) g.z <;> by_cases q : g.reduced <;>
    unfold reduced opposite at q <;> simp [ticket,units,reduced,opposite,h,q]

def targetSet := (A.tape.rect t (A.org g.p) (A.rest g.p)).S ∩ A.B
def oldSet := (A.tape.band t (A.org g.p) (A.rest g.p)).T ∩ A.tape.U t

theorem target_len (a : A.Valid) : len A.w g.targetSet = (A.geo g.p).u := by
  change _ = len (part A.w (A.tape.U t)) g.targetSet
  rw [len_part,inter_eq_left.mpr (show g.targetSet ⊆ A.tape.U t from inter_subset_right.trans (A.tape.subset a.1))]

theorem old_len : len A.w g.oldSet = (A.geo g.p).R := (len_part _ _ _).symm

theorem old_le : len A.w g.oldSet ≤ g.denom := by
  rw [g.old_len]
  exact le_add_of_nonneg_right (A.geo g.p).hl

theorem old_mem (u : K) : A.loc (g.ticket u).d ∈ g.oldSet := by
  have h := g.p.property.1.acts
  rcases g.choice u with e|e <;> rw [e]
  · exact mem_inter.mpr ⟨h.2.1,A.tape.memU.mpr h.1.1⟩
  exact mem_inter.mpr ⟨(A.tape.band t _ _).small h.2.2,A.tape.memU.mpr h.1.2.1⟩

#print axioms ticket_inj
#print axioms ticket_price
#print axioms old_mem
end Arrow
end
end Aloha.Frame
