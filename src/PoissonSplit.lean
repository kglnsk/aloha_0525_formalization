import PoissonDiagonal

/-! Superposition and independence for a finite set of atom types,
summing over arbitrarily large counts. -/
namespace Aloha.Poisson
open Finset Real
noncomputable section

theorem regroup {h : ℕ → ℕ → ℝ} (s : Summable (fun p : ℕ × ℕ => h p.1 p.2)) :
    ∑' n, diag h n = ∑' i, ∑' j, h i j := by
  let e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  have t : Summable (fun p => h (e p).1 (e p).2) := e.summable_iff.mpr s
  rw [← s.tsum_prod,← e.tsum_eq (fun p => h p.1 p.2), t.tsum_sigma]
  apply tsum_congr
  intro n
  rw [diag, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ h,
    ← sum_finset_coe,tsum_fintype]
  rfl

variable {K : Type} [Fintype K] {w v : K → ℝ} {f : Multiset K → ℝ}

theorem mixed_summable (wn : 0 ≤ w) (vn : 0 ≤ v) (b : Bdd f) :
    Summable (fun p : ℕ × ℕ => mixed w v f p.1 p.2) := by
  obtain ⟨B,_,h⟩ := b
  have a := (Volume.expSeries (size w)).summable
  have c := (Volume.expSeries (size v)).summable
  have p := size_nn wn
  have q := size_nn vn
  have t := (a.mul_of_nonneg c (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity)).mul_left B
  refine Summable.of_norm_bounded t fun x => ?_
  rw [Real.norm_eq_abs]
  have z : ∀ l, |vol v x.2 (fun r => f (l+r))| ≤ B*coeff (size v) x.2 :=
    fun l => vol_bound vn (fun r => h (l+r)) _
  apply le_trans (vol_bound wn z x.1)
  unfold coeff
  exact le_of_eq (by ring)

theorem exchange (v0 : 0 ≤ v) (b : Bdd f) (w : K → ℝ) (i : ℕ) :
    HasSum (fun j => mixed w v f i j) (vol w i (fun x => U v (fun y => f (x+y)))) := by
  induction i generalizing f with
  | zero =>
    simpa [mixed,vol,U] using (summable v0 b).hasSum
  | succ i ih =>
    have a (k : K) := (ih (b.comp (fun z => k ::ₘ z))).mul_left (w k)
    have t := (hasSum_sum (s:=univ) (fun k _ => a k)).div_const (i+1)
    simp only [mixed,vol,Multiset.cons_add] at t ⊢
    exact t

theorem split (wn : 0 ≤ w) (vn : 0 ≤ v) (b : Bdd f) :
    U (w+v) f = U w (fun x => U v (fun y => f (x+y))) := by
  unfold U
  simp_rw [vol_add]
  rw [regroup (mixed_summable wn vn b)]
  exact tsum_congr fun i => (exchange vn b w i).tsum_eq

theorem bdd_inner {A : Type} (wn : 0 ≤ w) {g : A → Multiset K → ℝ}
    (b : ∃ B, 0 ≤ B ∧ ∀ x y, |g x y| ≤ B) : Bdd (fun x => U w (g x)) := by
  obtain ⟨B,c,p⟩ := b
  exact ⟨B*exp (size w),by positivity,fun x => U_bound wn (p x)⟩

theorem bdd_split (wn : 0 ≤ w) (b : Bdd f) :
    Bdd (fun x => U w (fun y => f (x+y))) := by
  obtain ⟨B,c,p⟩ := b
  exact bdd_inner wn ⟨B,c,fun x y => p (x+y)⟩

@[simp] theorem zero (f : Multiset K → ℝ) : U 0 f = f 0 := by
  unfold U
  rw [tsum_eq_single 0]
  · rfl
  · intro n ne
    cases n
    · contradiction
    simp [vol]

#print axioms split
end
end Aloha.Poisson
