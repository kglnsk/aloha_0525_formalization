import AwayPair

/-! A point in a wing selects the unique earlier partner of the
other point, and hence the region controlling its second-row price. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


abbrev breadth (A : Frame P K t) (z : Multiset K) (k l : K) :=
  len (part A.w A.B) (A.tape.wing t z k l)

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  {k l : K} (f : A.tape.ready t z) (g : A.tape.groups t z = {k,l})
  (h : Time.Pair A.H t u v) (b : A.loc v ∈ A.tape.wing t z k l)
include s f g

include p in
theorem width_wing :
    len A.w (A.tape.insideSet t z k) = A.breadth z k l + A.span W z := by
  rw [A.tape.wing_sum t A.w z k l,p.both_inside s.out f.1 g,span,len_part A.w A.B (W.window z).E]

include w h b

theorem wing_old : ¬Multiple A.H t u ∧ ¬Fresh A.H t u ∧
    ∃ d, A.loc d = l ∧ Earlier A.H t u d := by
  have r := Tape.wing_misses g b
  obtain ⟨d,y,_,a⟩ := s.missed_old w.2.1 h (show l ∈ _ by simp [r])
  exact ⟨s.few_unique w.2.1 f.1 h (by rw [r,card_singleton]),fun i => i.earlier a,d,y,a⟩

omit h in
theorem wing_order (a : A.Separate q) (h : Time.Pair A.H t q.a v) :
    A.secondAmount q ≤ delta - A.n.sigma * len A.w (A.tape.insideSet t z l) - A.n.bonus := by
  have e := s.old_missed w.2.1 f.1 h a.root.earlier
  rw [Tape.wing_misses g b,mem_singleton] at e
  rw [← e]
  exact a.two_price w s f h f.1

theorem wing_side :
    A.sideCost W z u v ≤ delta - A.n.sigma * len A.w (A.tape.insideSet t z l) - A.n.bonus +
      eta := by
  obtain ⟨m,n,_⟩ := s.wing_old w f g h b
  have e := s.no_pair w.2.1 f.1 h.left h.right
  rw [sideCost,s.no_insertion w.2.1 h m,add_zero,if_pos (h.second.mpr ⟨n,m,e⟩)]
  apply add_le_add_left
  rcases split_options w h e W with ⟨q,a,rfl,y,d⟩|⟨q,a,_,_⟩|y
  · rw [y,d,add_zero]
    exact s.wing_order w f g b a h
  · exact False.elim (a.excludes_ready w s f)
  rw [y,zero_add]
  have i : len A.w (A.tape.insideSet t z l) ≤ A.a :=
    (len_le A.wn (A.tape.inside_sub _ _ _)).trans_eq (length_at w)
  exact (A.reserved_full u).trans (w.2.2.2.enhanced.trans
    (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left i w.2.2.2.verified.basic.sigma_nn)) le_rfl))

#print axioms wing_old
#print axioms wing_side
end Parts

end
end Aloha.Frame
