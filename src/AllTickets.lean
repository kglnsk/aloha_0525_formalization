import InverseMass

/-! A common scene on an arbitrary realized path. Different times or
different replacement labels give disjoint sets of tickets. -/
namespace Aloha
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P K : Type} {t T : ℕ}

namespace Time
structure Lot (P : Type) where
  old : History P
  vertex : P → Prop
  tickets : Finset (Ticket P)

def gather (H : History P) (F : ℕ → P → Lot P) : Scene P :=
  ⟨H,fun t d => (F t d).old,fun t d => (F t d).vertex⟩

theorem all_lots [Fintype P] {H : History P} (leg : Legal H) (F : ℕ → P → Lot P)
    (b : ℕ → P → ℝ)
    (ok : ∀ t < T, ∀ d, ∀ q ∈ (F t d).tickets, q.s = t ∧ q.d = d ∧ Incidence (gather H F) q)
    (pay : ∀ t < T, ∀ d, b t d ≤ ∑ q ∈ (F t d).tickets, amount (price (gather H F) q))
    (L : ℕ → ℝ) :
    (∑ t ∈ range T, ∑ d, b t d) ≤ ∑ t ∈ range T, fundedCost H L t := by
  let I := range T ×ˢ (univ : Finset P)
  let V := fun i : ℕ × P => (F i.1 i.2).tickets
  have status : ∀ i ∈ I, ∀ q ∈ V i, (q.s,q.d) = i ∧ Incidence (gather H F) q := by
    intro i hi q h
    obtain ⟨x,y,z⟩ := ok _ (mem_range.mp (mem_product.mp hi).1) i.2 q h
    exact ⟨Prod.ext x y,z⟩
  have dis : (I : Set (ℕ × P)).PairwiseDisjoint V := by
    intro i hi j hj n
    exact disjoint_left.mpr fun q x y =>
      n ((status i hi q x).1.symm.trans (status j hj q y).1)
  have joined : ∀ q ∈ I.biUnion V, Incidence (gather H F) q ∧ q.s < T := by
    intro q m
    obtain ⟨i,l,h⟩ := mem_biUnion.mp m
    obtain ⟨rfl,z⟩ := status i l q h
    exact ⟨z,mem_range.mp (mem_product.mp l).1⟩
  have z := time_funding (C:=gather H F) (T:=T) leg (I.biUnion V)
    (fun q h => (joined q h).1) (fun q h => (joined q h).2) L
  rw [sum_biUnion dis,show I = range T ×ˢ univ from rfl,sum_product] at z
  exact le_trans (sum_le_sum fun t m => sum_le_sum fun d _ => pay t (mem_range.mp m) d) z
end Time

namespace Frame
variable [Fintype K] [Fintype P] {A : Frame P K t} {d : P}

def offer (A : Frame P K t) (d : P) : Lot P :=
  if h : A.tape.Ends t ∧ (A.candidates d).Nonempty then
    let B := A.replace d (best_inverse h.1 h.2).choose
    ⟨B.H,B.present,B.tickets d (A.loc d)⟩
  else ⟨A.H,A.present,∅⟩

theorem offer_valid (endq : A.tape.Ends t) {C : Scene P} (e : Through C.now A.H t)
    (l : C.old t d = (A.offer d).old) (r : C.vertex t d = (A.offer d).vertex) :
    (∀ q ∈ (A.offer d).tickets, q.s = t ∧ q.d = d ∧ Incidence C q) ∧
    A.inflow d ≤ ∑ q ∈ (A.offer d).tickets, amount (Time.price C q) := by
  by_cases k : (A.candidates d).Nonempty
  · have z := best_inverse endq k
    let u := z.choose
    have a : (A.replace d u).Valid := (mem_candidates.mp z.choose_spec.1).1
    rw [offer,dif_pos ⟨endq,k⟩] at l r ⊢
    change C.old t d = (A.replace d u).H at l
    change C.vertex t d = (A.replace d u).present at r
    constructor
    · intro q m
      have i := ticket_index m
      obtain ⟨g,f,rfl⟩ := mem_image.mp m
      exact ⟨i.1,i.2,Arrow.incidence a endq f (A.replaced _ _ e) l r⟩
    exact z.choose_spec.2.trans_eq (ticket_sum a l r (A.loc d)).symm
  simp [offer,k,no_candidates k]

theorem path_funding {H : History P} (leg : Legal H) (F : (s : ℕ) → Frame P K s)
    (endq : ∀ s < T, (F s).tape.Ends s) (e : ∀ s < T, Through H (F s).H s) (L : ℕ → ℝ) :
    (∑ s ∈ range T, ∑ d, (F s).inflow d) ≤ ∑ s ∈ range T, fundedCost H L s := by
  let G := fun s => (F s).offer
  have h (s : ℕ) (u : s < T) (d : P) := offer_valid (d:=d)
    (C:=gather H G) (endq s u) (e s u) rfl rfl
  exact all_lots leg G _ (fun s u d => (h s u d).1) (fun s u d => (h s u d).2) L

#print axioms path_funding
end Frame
end
end Aloha
