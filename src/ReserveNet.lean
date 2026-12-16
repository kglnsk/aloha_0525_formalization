import ReserveCaps

/-! Net reserve cost at a mixed pair. With one closing, the refined
bonus is used. With two or more, the withdrawals cover the whole bill. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K : Type} [Fintype K] {t : ℕ} {A : Frame Q K t} {x y d : Q}

variable {S : Finset K}

theorem win_pos : 0 < win := by norm_num [win,beta,phi,J,xi,delta]

theorem single_reserve (m : Mixed A.H t) (e : (closings A.H t).card = 1)
    (q : S ⊆ A.B) (g : ∀ i, i < t → ∀ d, Time.Pair A.H i x d → S ⊆ A.tape.ask i) :
    A.reserved x ≤ Scalar.Pi (len A.w S) + J * L2 := by
  have b : len A.w S ≤ A.baseWidth x := len_le A.wn (fun k a => mem_inter.mpr
    ⟨A.mem_region.mpr fun i l d r => g i l d r a,q a⟩)
  unfold reserved
  split
  · have f : A.addRate x ≤ J := by
      simp only [addRate,bonusCap,m,e,le_refl,true_and,if_true]
      split
      · exact le_rfl
      exact Jpos.le
    exact add_le_add (pi_anti b) (mul_le_mul_of_nonneg_right f (by norm_num [L2]))
  exact add_nonneg (pi_nonneg _) (mul_nonneg Jpos.le (by norm_num [L2]))

variable [Fintype Q]

theorem reserve_net (h : Pricing.Basic A.n) (p : Time.Pair A.H t x y) (f : Fresh A.H t y)
    (cl : (closings A.H t).Nonempty) (q : S ⊆ A.B)
    (g : ∀ i, i < t → ∀ d, Time.Pair A.H i x d → S ⊆ A.tape.ask i) (L : ℕ → ℝ) :
    A.restoredCost - gross A.H L t ≤ max (delta-rho-A.n.mix-A.n.sigma*len A.w S) 0 := by
  rw [restored_mixed p f]
  by_cases a : Backed A.H t x
  · have m : Mixed A.H t := ⟨x,y,p,a.notFresh,f⟩
    rw [m.gross (a.noD p.left)]
    by_cases c : (closings A.H t).card = 1
    · rw [c,Nat.cast_one,one_mul]
      exact (sub_le_sub (single_reserve m c q g) (le_refl win)).trans (single_net h (len_nn A.wn _))
    apply le_max_of_le_right
    have e : (2:ℝ) ≤ (closings A.H t).card := by
      have := card_pos.mpr cl
      exact_mod_cast (show 2 ≤ (closings A.H t).card by omega)
    exact sub_nonpos.mpr ((A.reserved_full _).trans ((by
      norm_num [W,lamR,mu,nu,phi,J,xi,delta,L2,Price.L,win,beta] : W ≤ 2*win).trans
      (mul_le_mul_of_nonneg_right e win_pos.le)))
  rw [reserved_none a]
  exact le_max_of_le_right (sub_nonpos.mpr (gross_nonneg _ _ _))

omit [Fintype Q] in
theorem restored_multiple (p : Time.Pair A.H t x y) (e : ¬Earlier A.H t x y)
    (m : Multiple A.H t x) : A.reserved x ≤ lamR :=
  reserved_ordinary (fun b => b.one p e m)

theorem mixed_multiple (p : Time.Pair A.H t x y) (f : Fresh A.H t y) (m : Multiple A.H t x)
    (q : S ⊆ A.B) (g : ∀ i, i < t → ∀ d, Time.Pair A.H i x d → S ⊆ A.tape.ask i) :
    A.restoredCost ≤ Scalar.Pi (len A.w S) := by
  rw [restored_mixed p f]
  exact reserved_pi (fun b => b.one p (fun e => f.earlier e.flip) m) q g

#print axioms reserve_net
#print axioms mixed_multiple
end
end Aloha.Frame
