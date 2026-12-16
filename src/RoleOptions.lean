import OutsidePair

/-! A surviving point, a reversible order and a restored reserve
are mutually exclusive for a fixed label on a nonrepeated pair. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem bill_options (w : A.Valid)
    (e : A.regularBill W u = A.hitBill u + A.aloneBill W u) :
    (∃ q, A.Separate q ∧ q.a = u ∧ A.regularBill W u = A.secondAmount q) ∨
    (∃ q, A.Alone q ∧ q.b = u ∧ A.regularBill W u = A.lastAmount W) ∨
    A.regularBill W u = 0 := by
  by_cases a : ∃ q, A.Separate q ∧ q.a = u
  · obtain ⟨q,g,rfl⟩ := a
    have r : A.aloneBill W q.a = 0 := Role.per_off _ _ _ (fun _ f => f.no_second w g)
    exact .inl ⟨q,g,rfl,by rw [e,r,g.paid w.2.1,add_zero]⟩
  have qzero : A.hitBill u = 0 := Role.per_off _ _ _ (fun d g h => a ⟨d,g,h⟩)
  rw [qzero,zero_add] at e
  right
  by_cases b : ∃ q, A.Alone q ∧ q.b = u
  · obtain ⟨q,g,rfl⟩ := b
    exact .inl ⟨q,g,rfl,e.trans (g.paid w.2.1 W)⟩
  exact .inr (e.trans (Role.per_off _ _ _ (fun d g h => b ⟨d,g,h⟩)))

theorem split_options (w : A.Valid) (h : Time.Pair A.H t u v) (e : ¬Earlier A.H t u v)
    (W : Reference.Word K J I) :
    (∃ q, A.Separate q ∧ q.a = u ∧ A.regularBill W u = A.secondAmount q ∧ A.reserved u = 0) ∨
    (∃ q, A.Alone q ∧ q.b = u ∧ A.regularBill W u = solo ∧ A.reserved u = 0) ∨
    A.regularBill W u = 0 := by
  rcases bill_options (W:=W) w (bill_new w h e) with ⟨q,a,rfl,p⟩|⟨q,a,rfl,p⟩|p
  · exact .inl ⟨q,a,rfl,p,reserved_none (a.no_reserve w)⟩
  · rw [lastAmount,h.arity,if_neg (by decide : (2:ℕ) ≠ 1)] at p
    exact .inr (.inl ⟨q,a,rfl,p,reserved_none (a.no_reserve w.2.1)⟩)
  exact .inr (.inr p)

theorem Alone.group (a : A.Alone q) (w : A.Valid) (s : A.Parts z x) :
    A.loc q.a ∈ A.tape.groups t z :=
  Tape.mem_groups.mpr ⟨_,s.exact_old w.2.1 q.i.isLt a.root.pair.flip
    a.2.2.1 (a.hits w).1⟩

theorem Alone.not_pending (a : A.Alone q) : ¬A.tape.pending t (A.loc q.a) := a.2.1.1.2.2

theorem Alone.excludes_ready (a : A.Alone q) (w : A.Valid) (s : A.Parts z x)
    (r : A.tape.ready t z) : False := a.not_pending (r.2.2.2 _ (a.group w s))

theorem Separate.group_pending (a : A.Separate q) :
    A.tape.pending t (A.loc q.b) := a.2.1.2.1

#print axioms split_options
#print axioms Alone.excludes_ready

end
end Aloha.Frame
