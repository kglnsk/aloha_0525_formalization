import RoleTotals

/-! Vanishing rules, before applying prices. A fresh label pays no
direct bill. At an unrepeated pair only row two and the survivor
payment can apply. At a repeated pair only rows one and four can apply. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem bill_fresh (h : Fresh A.H t u) : A.regularBill W u = 0 := by
  have a : A.joined u = 0 := Role.per_off _ _ _ (fun _ q e => h.earlier (e ▸ q.root.earlier))
  have b : A.extraBill u = 0 := Role.per_off _ _ _ (fun _ q e => h.earlier (e ▸ q.root.earlier.flip))
  have c : A.hitBill u = 0 := Role.per_off _ _ _ (fun _ q e => h.earlier (e ▸ q.root.earlier))
  have d : A.aloneBill W u = 0 := Role.per_off _ _ _ (fun _ q e => h.earlier (e ▸ q.earlier))
  rw [regularBill,a,b,c,d,add_zero,add_zero,add_zero]

theorem bill_short (w : A.Valid) (h : ∀ d, A.H t d → ¬Earlier A.H t u d) :
    A.regularBill W u = A.hitBill u + A.aloneBill W u := by
  have a : A.joined u = 0 :=
    Role.per_off _ _ _ (fun _ q e => h _ q.hits.2 (e ▸ q.root.earlier))
  have b : A.extraBill u = 0 := by
    refine Role.per_off _ _ _ ?_
    intro r q e
    obtain ⟨_,p,g⟩ := q.repeated w
    exact h _ p.right (e ▸ g)
  rw [regularBill,a,b,zero_add,zero_add]

theorem bill_new (w : A.Valid) (h : Time.Pair A.H t u v) (g : ¬Earlier A.H t u v) :
    A.regularBill W u = A.hitBill u + A.aloneBill W u := by
  apply bill_short w
  intro d a p
  rcases (h.mem d).mp a with rfl|rfl
  · obtain ⟨_,_,p⟩ := p
    exact p.ne rfl
  exact g p

theorem bill_single (w : A.Valid) (h : Single A.H t u) :
    A.regularBill W u = A.hitBill u + A.aloneBill W u := by
  apply bill_short w
  rintro d a ⟨_,_,p⟩
  exact p.ne ((h d).mp a).symm

theorem bill_multiple (w : A.Valid) (h : Multiple A.H t u)
    (g : A.regularBill W u = A.hitBill u + A.aloneBill W u) :
    A.regularBill W u = 0 := by
  have a : A.hitBill u = 0 :=
    Role.per_off _ _ _ (fun _ q e => q.root.one w.2.1 (e.symm ▸ h))
  have b : A.aloneBill W u = 0 := by
    refine Role.per_off _ _ _ ?_
    rintro r q rfl
    exact q.reverse.one w.2.1 h
  rw [g,a,b,add_zero]

theorem bill_backed (w : A.Valid) (h : Backed A.H t u)
    (g : A.regularBill W u = A.hitBill u + A.aloneBill W u) :
    A.regularBill W u = 0 := by
  have a : A.hitBill u = 0 :=
    Role.per_off _ _ _ (fun _ q e => q.no_reserve w (e.symm ▸ h))
  have b : A.aloneBill W u = 0 :=
    Role.per_off _ _ _ (fun _ q e => q.no_reserve w.2.1 (e.symm ▸ h))
  rw [g,a,b,add_zero]

theorem bill_repeat (w : A.Valid) (h : Time.Pair A.H t u v) (g : Earlier A.H t u v) :
    A.regularBill W u = A.joined u + A.extraBill u := by
  have a : A.hitBill u = 0 :=
    Role.per_off _ _ _ (fun _ q e => q.no_repeat w.2.1 h.right (e.symm ▸ g))
  have b : A.aloneBill W u = 0 :=
    Role.per_off _ _ _ (fun _ q e => q.no_repeat w h.right (e.symm ▸ g))
  rw [regularBill,a,b,add_zero,add_zero]

theorem bill_triple (w : A.Valid) (h : arity A.H t = 3) : A.regularBill W u = A.joined u := by
  have a : A.hitBill u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by have := q.size; omega)
  have b : A.aloneBill W u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by have := q.size w; omega)
  have c : A.extraBill u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by obtain ⟨_,p,_⟩ := q.repeated w; have := p.arity; omega)
  rw [regularBill,a,b,c,add_zero,add_zero,add_zero]

theorem bill_many (w : A.Valid) (h : 4 ≤ arity A.H t) : A.regularBill W u = 0 := by
  have a : A.hitBill u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by have := q.size; omega)
  have b : A.aloneBill W u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by have := q.size w; omega)
  have c : A.extraBill u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by obtain ⟨_,p,_⟩ := q.repeated w; have := p.arity; omega)
  have d : A.joined u = 0 :=
    Role.per_off _ _ _ (fun _ q _ => by have := q.size; omega)
  rw [regularBill,a,b,c,d,add_zero,add_zero,add_zero]

#print axioms bill_many
#print axioms bill_repeat

end
end Aloha.Frame
