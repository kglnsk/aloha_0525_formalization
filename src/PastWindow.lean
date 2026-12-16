import TriangleVolumes
import TwoCases

/-! Several exterior groups. A positive contribution away from E
can survive only on a triple whose three missed sets form a triangle.
The volume with four packets is spent in this branch alone. -/
namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar Groups
open scoped Classical
noncomputable section

variable {K I G : Type} [Fintype K] [Fintype G] (P : Window K I) {w : K → ℝ}
  {a b h : ℝ} {n : Profile} {f : Multiset K → ℝ}

omit [Fintype K] [Fintype G] in
theorem net_nonpos {x : Multiset K} (q : P.accepts x → f x ≤ 0) : P.net f x ≤ 0 := by
  by_cases u : P.accepts x
  · rw [P.net_eq u]
    exact q u
  exact (P.net_zero u _).le

structure TriangleCap (w : K → ℝ) (miss : K → Edge G) (f : Multiset K → ℝ)
    (h : ℝ) (n : Profile) : Prop where
  low : ∀ x, lives w x → P.accepts x → x.card ≤ 2 → f x ≤ 0
  triple : ∀ x, lives w x → P.accepts x → x.card = 3 → 0 < f x →
    Triangle (imageSet miss x) ∧ f x ≤ beta+3*n.G1/2-h
  many : ∀ x, lives w x → P.accepts x → 4 ≤ x.card → f x ≤ -h

theorem tri_away {miss : K → Edge G} (wn : 0 ≤ w) (hb : 0 ≤ b) (eq : b+size w = a)
    (bf : Bdd f) (p : Prices a h n) (hm : h ≤ M) (u : P.TriangleCap w miss f h n) :
    U w (P.net f) ≤ beta'*b^2/2 := by
  let T := fun x => P.accepts x ∧ lives w x ∧ x.card = 3 ∧ 0 < f x
  have t := tri_total (T:=T) (E:=P.accepts) miss wn
    (fun x z => (u.triple x z.2.1 z.1 z.2.2.1 z.2.2.2).1)
    (fun x y z => P.up x y z.1) hb p.nonneg hm
    (G1:=n.G1) (by rw [eq]; exact p.core)
  have cut := truncate_le wn (P.net_bdd bf) 5 fun x l e =>
    P.net_nonpos fun q => (u.many x l q (by omega)).trans (neg_nonpos.mpr p.nonneg)
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one] at cut
  have low (k : ℕ) (g : k ≤ 2) : vol w k (P.net f) ≤ 0 :=
    vol_nonpos wn fun x l e => P.net_nonpos fun q => u.low x l q (e.le.trans g)
  have v3 : vol w 3 (P.net f) ≤ (beta+3*n.G1/2-h)*vol w 3 (ind T) := by
    apply event_le wn
    intro x l e
    by_cases q : P.accepts x
    · rw [P.net_eq q]
      by_cases d : 0 < f x
      · rw [if_pos (show T x from ⟨q,l,e,d⟩)]
        exact (u.triple x l q e d).2
      simpa [T,d] using le_of_not_gt d
    simp [P.net_zero q,T,q]
  have v4 : vol w 4 (P.net f) ≤ -h*vol w 4 (ind P.accepts) := by
    apply event_le wn
    intro x l e
    by_cases q : P.accepts x
    · rw [P.net_eq q,if_pos q]
      exact u.many x l q e.ge
    rw [P.net_zero q,if_neg q]
  linarith only [cut,t,low 0 (by decide),low 1 (by decide),low 2 le_rfl,v3,v4]

structure PastCap (w : K → ℝ) (f : Multiset K → ℝ) (a b h : ℝ) (n : Profile) : Prop where
  tail : HitTail w P.E f a h
  lines : ∀ k ∈ P.E, w k ≠ 0 →
    PairLine w P.E f h k (singleBase a b h n + (psi-eta)) (Ypast a n)
  cases : (PairLimit w P.E f h (-beta) ∧ P.NoExcess w f) ∨
    (PairLimit w P.E f h (-beta-beta') ∧
     ∃ (G : Type) (_ : Fintype G) (miss : K → Edge G),
        P.TriangleCap (outside w (· ∈ P.E)) miss f h n)

theorem past_case (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w P.E = b)
    (pr : Prices a h n) (hm : h ≤ M) (m : Mixed a b h n) (bf : Bdd f)
    (cap : P.PastCap w f a b h n) : U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  rw [P.split_bill wn l bf]
  rcases cap.cases with ⟨u,v⟩|⟨u,G,inst,miss,v⟩
  · have j := past_group (d:=0) wn ap eq l pr m bf cap.tail cap.lines (by simpa using u)
    exact add_nonpos (by simpa using j) (P.away_nonpos wn bf v)
  have z := past_group wn ap eq l pr m bf cap.tail cap.lines u
  have e : b+size (outside w (· ∈ P.E)) = a := by rw [size_cut,l,eq]; ring
  have k := P.tri_away (outside_nn wn _) ((len_nn wn _).trans l.le) e bf pr hm v
  linarith only [z,k]

#print axioms past_case
end
end Aloha.Window
