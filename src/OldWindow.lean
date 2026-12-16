import LevelCosts

/-! Case of an earlier collision with no exterior packets. Compare the
adjusted excess with its bounds for a pair, three kinds of triple and
the entire remaining tail. The integral includes infeasible cells with
coefficient zero. -/
namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] (P : Window K I) {w : K → ℝ} {a h : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

structure OldCap (w : K → ℝ) (f : Multiset K → ℝ) (a h : ℝ) (n : Profile) : Prop where
  pair : ∀ x, lives w x → P.accepts x → x.card = 2 → f x ≤ F0 n - h
  triple : ∀ x, lives w x → P.accepts x → x.card = 3 →
    f x ≤ if Poisson.count P.core x = 3 then upper a - h
      else if Poisson.count P.core x = 2 then
        F1 n + (F1p n-F1 n)*ind P.accepts (x.filter (· ∈ P.core)) - h
      else 0
  many : ∀ x, lives w x → P.accepts x → 4 ≤ x.card → f x ≤ -h

omit [Fintype K] in
theorem old_min (z : P.emptyOld) {x : Multiset K} (q : P.accepts x) : 2 ≤ x.card := by
  obtain ⟨i,e⟩ := z
  have t := q i
  rw [e,zero_add] at t
  exact t.trans (count_bound _ _)

theorem old_pair {x : Multiset K} (q : P.accepts x) (e : x.card = 2) :
    Poisson.count P.core x = 2 := by
  have b : Within P.core x := by
    intro k hk
    obtain ⟨y,rfl⟩ := Multiset.exists_cons_of_mem hk
    rw [Multiset.card_cons] at e
    rw [P.memCore]
    intro i p
    have t := q i
    rw [p,zero_add,count_one] at t
    have := count_bound (P.old i) y
    split at t <;> first | assumption | omega
  exact (count_self b).trans e

def old0 (a : ℝ) (n : Profile) (x : Multiset K) :=
  ((if x.card = 2 then F0 n else 0) + (if x.card = 3 then upper a else 0))*ind P.accepts x

def old1 (n : Profile) (x y : Multiset K) :=
  if x.card = 2 then F1 n*ind P.accepts (x+y)+(F1p n-F1 n)*ind P.accepts x else 0

theorem old_point (z : P.emptyOld) (p : P.OldCap w f a h n) (hn : 0 ≤ h)
    {x y : Multiset K} (ix : lives (part w P.core) x)
    (oy : lives (outside w (· ∈ P.core)) y) :
    P.net f (x+y) + (if 2 ≤ x.card then h else 0)*ind P.accepts (x+y) ≤
      (if y.card = 0 then P.old0 a n x else 0) + (if y.card = 1 then P.old1 n x y else 0) := by
  by_cases q : P.accepts (x+y)
  · have l := lives_add (part_live ix) (outside_live oy)
    have m := P.old_min z q
    have r := inside_back ix oy
    have c : Poisson.count P.core (x+y) = x.card := congrArg Multiset.card r
    rw [P.net_eq q]
    rcases (show (x+y).card = 2 ∨ (x+y).card = 3 ∨ 4 ≤ (x+y).card by omega) with e|e|e
    · have h2 := p.pair _ l q e
      have u := c.symm.trans (P.old_pair q e)
      rw [Multiset.card_add] at e
      have v : y = 0 := Multiset.card_eq_zero.mp (by omega)
      subst y
      simp only [add_zero] at q h2 ⊢
      simp [old0,u,ind,q]
      linarith
    · have h3 := p.triple _ l q e
      rw [c,r] at h3
      rw [Multiset.card_add] at e
      by_cases d : x.card = 3
      · have v : y = 0 := Multiset.card_eq_zero.mp (by omega)
        subst y
        simp only [add_zero] at q h3 ⊢
        simp [old0,d,ind,q] at h3 ⊢
        linarith
      by_cases t : x.card = 2
      · rw [if_neg d,if_pos t] at h3
        rw [old1,if_pos t,if_neg (show y.card ≠ 0 by omega),if_pos (show y.card = 1 by omega),
          if_pos (show 2 ≤ x.card by omega),show ind P.accepts (x+y) = 1 by simp [ind,q]]
        linarith
      have u : x.card < 2 := by omega
      simp [d,t] at h3
      simpa only [if_neg (not_le.mpr u),if_neg (show y.card ≠ 0 by omega),
        if_neg (show y.card ≠ 1 by omega),zero_mul,add_zero] using h3
    · have u := p.many _ l q e
      rw [Multiset.card_add] at e
      have a0 : (if y.card = 0 then P.old0 a n x else 0) = 0 := by
        split
        · simp [old0,show x.card ≠ 2 by omega,show x.card ≠ 3 by omega]
        rfl
      have a1 : (if y.card = 1 then P.old1 n x y else 0) = 0 := by
        split
        · simp [old1,show x.card ≠ 2 by omega]
        rfl
      rw [a0,a1,show ind P.accepts (x+y) = 1 by simp [ind,q]]
      split <;> linarith
  have m : ¬P.accepts x := fun t => q (P.up x y t)
  simp [net,old0,old1,ind,q,m]

end
end Aloha.Window

namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] (P : Window K I) {w : K → ℝ} {a h : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

def pairPart (v : K → ℝ) (n : Profile) (x : Multiset K) :=
  F0 n*ind P.accepts x +
  (F1 n*vol v 1 (fun y => ind P.accepts (x+y)) + ((F1p n-F1 n)*size v)*ind P.accepts x)

theorem inner_old (wn : 0 ≤ w) (b : Bdd f) (z : P.emptyOld)
    (p : P.OldCap w f a h n) (hn : 0 ≤ h) {x : Multiset K} (ix : lives (part w P.core) x) :
    let v := outside w (· ∈ P.core)
    inner v (P.net f) x + (if 2 ≤ x.card then h else 0)*inner v (ind P.accepts) x ≤
      (if x.card = 2 then P.pairPart v n x else 0) +
      (if x.card = 3 then upper a*ind P.accepts x else 0) := by
  let v := outside w (· ∈ P.core)
  have vn : 0 ≤ v := outside_nn wn _
  have g : Bdd (P.old1 n x) :=
    (((bdd_const (F1 n)).mul ((Bdd.indicator P.accepts).comp (x+·))).add
      (bdd_const ((F1p n-F1 n)*ind P.accepts x))).ite (bdd_const 0) (fun _ => x.card = 2)
  have u := scaled_levels vn ((P.net_bdd b).comp (x+·)) (bdd_const (P.old0 a n x))
    g ((Bdd.indicator P.accepts).comp (x+·)) 0 1 (if 2 ≤ x.card then h else 0)
    (fun _ oy => P.old_point z p hn ix oy)
  apply u.trans_eq
  unfold old1
  by_cases t : x.card = 2
  · simp [old0,t,pairPart,vol_plus,vol_mul,vol_const,coeff,v]
    ring
  simp [old0,t,vol_const,coeff,ite_mul]

theorem old_integral (wn : 0 ≤ w) (eq : size w = a) (b : Bdd f) (z : P.emptyOld)
    (p : P.OldCap w f a h n) (pr : Prices a h n) : U w (P.net f) ≤ 0 := by
  let r := part w P.core
  let s := outside w (· ∈ P.core)
  have rp : 0 ≤ r := part_nn wn _
  have sp : 0 ≤ s := outside_nn wn _
  have e : r+s = w := (add_comm _ _).trans (cut w _)
  have sz : size r + size s = a := by rw [← size_add,e,eq]
  have o := old_volumes rp sp P.up sz pr
  have B := Bdd.indicator P.accepts
  have c : Bdd (P.pairPart s n) := ((bdd_const _).mul B).add
    (((bdd_const _).mul (bdd_level sp B 1)).add ((bdd_const _).mul B))
  have t := later_levels rp (bdd_split sp (P.net_bdd b)) c ((bdd_const (upper a)).mul B)
    (bdd_split sp B) h (fun _ ix => P.inner_old wn b z p pr.nonneg ix)
  rw [← e,Poisson.split rp sp (P.net_bdd b)]
  unfold pairPart at t
  simp only [vol_plus,vol_mul] at t
  unfold mixed Poisson.inner at o
  linarith

theorem old_window (wn : 0 ≤ w) (eq : size w = a) (b : Bdd f) (z : P.emptyOld)
    (p : P.OldCap w f a h n) (pr : Prices a h n) :
    U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  rw [P.deduct w wn b,P.noE z]
  simpa [len,birth,min_eq_left Shape.cp.le] using P.old_integral wn eq b z p pr

#print axioms old_window
end
end Aloha.Window
