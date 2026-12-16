import LeafReference

/-! Exact disintegration of a true terminal word. A test statistic can
depend on the entire hidden configuration. -/
namespace Aloha.Reference.Word
open Finset Poisson Discrete Info Real
open scoped Classical
noncomputable section

variable {K J I : Type}

def TrueWord (P : Word K J I) (x : Multiset K) :=
  P.Cleared x ∧ (∀ j, Poisson.count (P.success j) x = 1) ∧ P.Open x

def certain (k : ℕ) := byCount 0 1 0 k
theorem certain_id (k : ℕ) : certain k = if k = 1 then 1 else 0 := by
  by_cases q : k = 0 <;> simp [certain,byCount,q]

variable [Fintype K] [Fintype J] {w : K → ℝ} {P : Word K J I}

theorem one_only (w : K → ℝ) (wn : 0 ≤ w) {f : Multiset K → ℝ} (b : Bdd f) :
    U w (fun x => certain x.card*f x) = vol w 1 f := by
  rw [show certain = byCount 0 1 0 from rfl,weighted wn b]
  ring

def originals (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    Family K J K False where
  S := P.success
  w := fun j => part w (P.success j)
  p := (cells s h wn).loc
  m := fun _ k => {k}
  H := fun j => size (part w (P.success j))
  ker := fun _ => certain
  disj := s.2
  support := fun _ _ z => by by_contra q; exact z (if_neg q)
  wn := fun _ => part_nn wn _
  pn := (cells s h wn).loc_nn
  total := (cells s h wn).loc_one
  hn := fun _ => size_nn (part_nn wn _)
  kn := fun _ n => by rw [certain_id]; split <;> norm_num
  kb := fun _ => bdd_byCount _ _ _ (fun n => n)
  cell := by
    intro j f b _
    rw [one_only _ (part_nn wn _) b,single_mass _ _ (part_ratio s h wn j)]
    exact le_rfl

theorem singletons (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w)
    {f : Multiset K → ℝ} (b : Bdd f) :
    (∏ j, (originals s h wn).H j) *
      ensemble (originals s h wn).p (originals s h wn).m univ f =
    U (∑ j, (originals s h wn).w j) (fun x => (originals s h wn).product univ x * f x) := by
  let R := originals s h wn
  apply le_antisymm (R.many univ b (fun e => e.elim))
  have g := R.many univ ((bdd_const (-1)).mul b) (fun e => e.elim)
  have e (x : Multiset K) : R.product univ x*(-1*f x) = -1*(R.product univ x*f x) := by ring
  simp_rw [e,U_mul] at g
  have t : ensemble R.p R.m univ (fun x => -1*f x) = -1*ensemble R.p R.m univ f := by
    rw [ensemble,ensemble,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [t] at g
  dsimp only [R] at g
  linarith only [g]

theorem actual (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w)
    {f : Multiset K → ℝ} (b : Bdd f) :
    U w (fun x => ind P.TrueWord x*f x) =
    (∏ j, size (part w (P.success j))) *
      ∑ x with (cells s h wn).Good x, joint (cells s h wn).loc x*f (∑ j, {x j}) := by
  have e := singletons s h wn ((Bdd.indicator P.Open).mul b)
  let R := originals s h wn
  have pr : ∑ j, R.w j = outside w (· ∈ P.idle) := projection s h
  rw [pr,← discard_idle] at e
  apply Eq.trans _ (e.symm.trans _)
  · apply U_congr wn
    intro x _
    have p : R.product univ x = if ∀ j, Poisson.count (P.success j) x = 1 then (1:ℝ) else 0 := by
      change ∏ j, certain (Poisson.count (P.success j) x) = _
      simp_rw [certain_id]
      rw [prod_ite_zero]
      simp
    rw [p]
    change ind P.TrueWord x * f x = ind P.Cleared x * _
    unfold ind TrueWord
    split_ifs <;> first | tauto | ring
  · congr 1
    rw [sum_filter,ensemble]
    refine sum_congr rfl fun x _ => ?_
    by_cases q : (cells s h wn).Good x
    · have l : P.Open (∑ j, (originals s h wn).m j (x j)) := (counted s h wn x).mp q
      rw [if_pos q,ind,if_pos l,one_mul]
      rfl
    have l : ¬P.Open (∑ j, (originals s h wn).m j (x j)) := mt (counted s h wn x).mpr q
    rw [if_neg q,ind,if_neg l,zero_mul,mul_zero]

#print axioms actual
end
end Aloha.Reference.Word
