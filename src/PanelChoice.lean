import ScalarEval

/-! At an internal node choose the panel ending there. In particular
this convention keeps the full σ' at a = 13/20. -/
namespace Aloha.TestProof
open Aloha.Tests Aloha.Matrix Normal
noncomputable section

structure InPanel (g : Panel) (t : ℝ) : Prop where
  mem : g ∈ Numeric.gaps
  t0 : 0 ≤ t
  t1 : t ≤ 1

structure Chosen (g : Panel) (t : ℝ) : Prop extends InPanel g t where
  first_or_inner : ell g = 1/20000 ∨ ell g < (prof g t).a

variable {g : Panel} {t : ℝ}

theorem InPanel.lr (p : InPanel g t) : ell g < endR g :=
  (gapLimits (x:=g.1) (y:=g.2) p.mem).2
theorem InPanel.lp (p : InPanel g t) : 0 < ell g :=
  (gapLimits (x:=g.1) (y:=g.2) p.mem).1
theorem InPanel.la (p : InPanel g t) : ell g ≤ (prof g t).a :=
  (lerp_eq p.t0 p.t1 p.lr.le).1
theorem InPanel.ar (p : InPanel g t) : (prof g t).a ≤ endR g :=
  (lerp_eq p.t0 p.t1 p.lr.le).2
theorem InPanel.ap (p : InPanel g t) : 0 < (prof g t).a := p.lp.trans_le p.la
theorem InPanel.verified (p : InPanel g t) : Pricing.Certified (prof g t) :=
  Pricing.certifyPanel (gapNodes (x:=g.1) (y:=g.2) p.mem) p.t0 p.t1
theorem InPanel.cashBound (p : InPanel g t) : cash g t ≤ Scalar.budget (prof g t).a (prof g t) :=
  le_sub_iff_add_le.mpr (budgetPanel (x:=g.1) (y:=g.2) p.mem p.t0 p.t1)

theorem InPanel.cut (p : InPanel g t) {q : ℚ} (e : q ∈ Numeric.knots) :
    Cut (ell g) (endR g) q :=
  Pricing.noSkip (gapNodes (x:=g.1) (y:=g.2) p.mem) e

theorem Chosen.closed (p : Chosen g t) (h : (prof g t).a ≤ 13/20) : short g = true := by
  have C := p.cut (q:=Numeric.send) (by decide +kernel)
  have f : (Numeric.send:ℝ) = 13/20 := by norm_num [Numeric.send]
  have z : ell g < (Numeric.send:ℝ) := by
    rcases p.first_or_inner with s|s <;> linarith
  exact decide_eq_true (Rat.cast_le.mp (C.resolve_left (not_le.mpr z)))

theorem coverAux {a : ℝ} {x y : Numeric.Node} {xs : List Numeric.Node}
    (h : Numeric.chain x (y::xs) = true) (lo : (x.a:ℝ) ≤ a)
    (strict : (x.a:ℝ) = 1/20000 ∨ (x.a:ℝ) < a) (hi : a ≤ (Numeric.high:ℝ)) :
    ∃ l r, (l,r) ∈ Numeric.pairs (x::y::xs) ∧ (l.a:ℝ) ≤ a ∧ a ≤ (r.a:ℝ) ∧
      ((l.a:ℝ) = 1/20000 ∨ (l.a:ℝ) < a) := by
  induction xs generalizing x y with
  | nil =>
    simp only [Numeric.chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,y,List.mem_cons_self,lo,by rwa [h.2],strict⟩
  | cons z zs ih =>
    by_cases c : a ≤ (y.a:ℝ)
    · exact ⟨x,y,List.mem_cons_self,lo,c,strict⟩
    obtain ⟨l,r,mem,h1,h2,h3⟩ := ih (Bool.and_eq_true _ _ |>.mp h).2
      (le_of_not_ge c) (.inr (lt_of_not_ge c))
    exact ⟨l,r,List.mem_cons_of_mem _ mem,h1,h2,h3⟩

theorem choose {a : ℝ} (lo : 1/20000 ≤ a) (hi : a ≤ 7) :
    ∃ g t, Chosen g t ∧ (prof g t).a = a := by
  obtain ⟨l,r,mem,x,y,z⟩ := coverAux (a:=a) Numeric.mesh
    (by simpa [Numeric.startNode,Numeric.low] using lo)
    (.inl (by simp [Numeric.startNode,Numeric.low])) (by simpa [Numeric.high] using hi)
  have p : (l,r) ∈ Numeric.panels := mem
  have pos := sub_pos.mpr (Pricing.leftRight p)
  let t := (a-l.a)/(r.a-l.a)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr x) pos.le
  have t1 : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  have eq : lerp t l.a r.a = a := by
    unfold lerp t
    field_simp
    ring
  rw [← gaps_map,List.mem_map] at p
  obtain ⟨⟨u,v⟩,h,q⟩ := p
  cases q
  exact ⟨(u,v),_,⟨⟨h,t0,t1⟩,by change _ ∨ _ < lerp t u.n.a v.n.a; rw [eq]; exact z⟩,eq⟩

#print axioms choose
end
end Aloha.TestProof
