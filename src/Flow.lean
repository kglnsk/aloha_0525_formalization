import VisitIntegral

/-! Sent and received assignments are compared before summing over
the population size. All labelled sums at a fixed size are finite. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}
variable {P : Type} [Fintype P]

abbrev chosen (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (loc : P → K) :=
  D.frame t wn (D.rowAt t w) loc

abbrev view (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (loc : P → K) :=
  (D.clip t).chosen t wn loc

def transfer (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (loc : P → K) :=
  (D.chosen t wn loc).sent - (D.chosen t wn loc).received

theorem transfer_le (P : Type) [Fintype P] (p : D.Represents t W)
    (e : D.Ends t) (wn : 0 ≤ w) :
    (∑ loc : P → K, iid w loc * (if W.TrueWord (cloud univ loc) then
      D.transfer t wn loc else 0)) ≤ 0 := by
  have b := sub_nonpos.mpr (exchange P p e wn (D.rowAt t w))
  rw [← sum_sub_distrib] at b
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun loc _ => ?_
  by_cases a : W.TrueWord (cloud univ loc)
  · simp only [if_pos a,transfer,chosen,mul_sub]
  simp [a]

#print axioms transfer_le

end
end Aloha.Tape


namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}
variable {P : Type} [Fintype P]

def nodeFlow (wn : 0 ≤ w) : NodeStat K (P → K) :=
  fun _ D t => D.transfer t wn

abbrev flow (wn : 0 ≤ w) (T : Tree K) (W : Word K J I) (D : Tape K) (t : ℕ) :=
  T.visit w (cloud (univ : Finset P)) (nodeFlow wn) W D t

def weighted (w : K → ℝ) (W : Word K J I) (g : (P → K) → ℝ) :=
  ∑ loc, iid w loc * (if W.TrueWord (cloud univ loc) then g loc else 0)

omit [Schedule] in
theorem weighted_add (w : K → ℝ) (W : Word K J I) (g f : (P → K) → ℝ) :
    weighted w W (fun x => g x + f x) = weighted w W g + weighted w W f := by
  rw [weighted,weighted,weighted,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

theorem weighted_branch (w : K → ℝ) (W : Word K J I) (S : Finset K)
    (f g h : (P → K) → ℝ) :
    weighted w W (fun loc => byCount (f loc) (g loc) (h loc) (Poisson.count S (cloud univ loc))) =
      weighted w (W.next₀ w S) f + weighted w (W.next₁ w S) g + weighted w (W.next₂ w S) h := by
  rw [weighted,weighted,weighted,weighted,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun loc _ => ?_
  simp only [Word.next₀,Word.next₁,Word.next₂,Word.true_quiet,Word.true_delivery,
    Word.true_collision,byCount]
  by_cases a : W.TrueWord (cloud univ loc)
  · simp only [a,if_true,true_and]
    split_ifs <;> first | ring1 | exfalso; omega
  simp [a]

#print axioms weighted_branch
end
end Aloha.Reference.Tree
