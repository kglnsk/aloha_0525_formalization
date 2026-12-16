import LogConstants
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! A counting proof of the forced-bit inequality. Unavailable
alternatives can be encoded by duplicating the first candidate. Ties
in reveal times need no tie-breaking. -/
namespace Aloha.Bits
open Finset Real
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]
abbrev Labels (ι : Type) := ι → Bool

/-- All feasible labels agreeing at the strictly later times
(which have already been revealed) agree at this cell. -/
def Forced (F : Finset (Labels ι)) (t : ι → ℝ) (x : Labels ι) (i : ι) : Prop :=
  ∀ y ∈ F, (∀ j, t i < t j → y j = x j) → y i = x i

def forcedSet (F : Finset (Labels ι)) (t : ι → ℝ) (x : Labels ι) :=
  univ.filter (Forced F t x)

def block (F : Finset (Labels ι)) (t : ι → ℝ) (x : Labels ι) :=
  Fintype.piFinset (fun i : ι => if Forced F t x i then univ else {x i})

variable {F : Finset (Labels ι)} {t : ι → ℝ} {x y : Labels ι}

theorem size (F : Finset (Labels ι)) (t : ι → ℝ) (x : Labels ι) :
    (block F t x).card = 2^(forcedSet F t x).card := by
  rw [block,Fintype.card_piFinset,forcedSet,← prod_const,prod_filter]
  exact prod_congr rfl fun i _ => by split <;> simp

theorem fixed {w : Labels ι} (h : w ∈ block F t x) (q : ¬ Forced F t x i) :
    w i = x i := by
  have l := Fintype.mem_piFinset.mp h i
  simpa [q] using l

theorem separate (F : Finset (Labels ι)) (t : ι → ℝ) :
    (F : Set (Labels ι)).PairwiseDisjoint (block F t) := by
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro w wx wy
  let D := univ.filter (fun i => x i ≠ y i)
  have dn : D.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨i,hi,last⟩ := exists_max_image D t dn
  have neq := (mem_filter.mp hi).2
  have agree (j : ι) (h : t i < t j) : x j = y j := by
    by_contra v
    exact not_le.mpr h (last j (mem_filter.mpr ⟨mem_univ _,v⟩))
  have p := fixed wx (i:=i) (fun u => neq (u y hy (fun j h => (agree j h).symm)).symm)
  have q := fixed wy (i:=i) (fun u => neq (u x hx agree))
  exact neq (p.symm.trans q)

/-- Summing over feasible choices, each forced bit buys a factor two. -/
theorem kraft (F : Finset (Labels ι)) (t : ι → ℝ) :
    ∑ x ∈ F, 2^(forcedSet F t x).card ≤ (2:ℕ)^Fintype.card ι := by
  simp_rw [← size,← card_biUnion (separate F t)]
  simpa [Labels,Fintype.card_fun] using (F.biUnion (block F t)).card_le_univ

/-- The extra constant d will be the log of the reference/true
unrestricted word factor. This is the entropy step without any
conditional probabilities or logarithms at zero. -/
theorem entropy (F : Finset (Labels ι)) (t : ι → ℝ) (d : ℝ) :
    (∑ x ∈ F, (1+d+log 2*(forcedSet F t x).card)) ≤
      if F.Nonempty then exp d * 2^Fintype.card ι else 0 := by
  split
  · have l : (∑ x ∈ F, (2:ℝ)^(forcedSet F t x).card) ≤ 2^Fintype.card ι := by
      exact_mod_cast kraft F t
    apply le_trans _ (mul_le_mul_of_nonneg_left l (exp_pos d).le)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := add_one_le_exp (d+↑(forcedSet F t x).card*log 2)
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at h
    linarith
  · rename_i h
    simp [not_nonempty_iff_eq_empty.mp h]

#print axioms kraft
#print axioms entropy
end
end Aloha.Bits
