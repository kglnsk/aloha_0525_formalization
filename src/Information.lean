import LeafScore

/-! Information inequality for every finite antichain of terminal words,
with no restriction on the number of Poisson points. -/
namespace Aloha.Reference
open Finset Poisson Discrete Info Real Price Normal
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] [Fintype I] {w : K → ℝ} {P : Word K J I}

namespace Word
def offset (w : K → ℝ) (J : Type) [Fintype J] :=
  (Fintype.card J:ℝ)*log lam - (lam-1)*size w

def contribution (P : Word K J I) (w : K → ℝ) :=
  exp (-size w)*U w (fun x => ind P.TrueWord x*(1+offset w J+P.information w x))

theorem factorization (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    P.contribution w = exp (-size w) * ((∏ j, size (part w (P.success j))) *
      ((1+(offset w J+P.d))*(cells s h wn).baseMass+(cells s h wn).extra)) := by
  rw [contribution,actual s h wn ((bdd_const _).add (P.bounded _))]
  congr 2
  rw [Cells.baseMass,pr,Cells.extra,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : joint (cells s h wn).loc x = 0
  · simp [e]
  rw [same_information s h wn x e]
  ring

omit [Fintype I] in
theorem shift (P : Word K J I) (w : K → ℝ) :
    exp (-size w) * (∏ j, size (part w (P.success j))) * exp (offset w J+P.d) =
    exp (-(lam*size w))*exp P.d*(∏ j, lam*size (part w (P.success j))) := by
  rw [offset,prod_mul_distrib,prod_const,card_univ,
    show (Fintype.card J:ℝ)*log lam - (lam-1)*size w+P.d =
      (Fintype.card J:ℝ)*log lam + (-(lam*size w)+size w+P.d) by ring,
    exp_add,exp_nat_mul,exp_log lam_pos,exp_add,exp_add,exp_neg (size w)]
  have l := exp_pos (size w)
  field_simp

theorem leaf_bound (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    P.contribution w ≤ exp (-(lam*size w))*P.mass w := by
  rw [factorization s h wn]
  have p := exp_pos (-size w)
  have q := (prod_nonneg (s:=univ) (fun j _ => (h.2 j).le))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((cells s h wn).terminalGain (offset w J+P.d)) q) p.le)
  rw [← mul_assoc,← mul_assoc,P.shift w]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower s h wn) (exp_pos (-(lam*size w))).le)
  exact le_of_eq (by ring)
end Word

theorem Tree.information (wn : 0 ≤ w) (W : Weights) (t : Tree K) (h : t.legal w W (Word.empty K)) :
    t.run w W (fun P => P.contribution w) ≤ 1 := by
  let g : Payoff K := fun P => exp (lam*size w)*P.contribution w
  have b : ∀ {U V : Type} [Fintype U] [Fintype V] (L : Word K U V),
      L.Separated → L.Over w → g L ≤ L.mass w := by
    intro U V _ _ L s q
    have r := Word.leaf_bound s q wn
    rw [exp_neg,inv_mul_eq_div] at r
    unfold g
    rw [mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp r
  have x := Tree.partial_bound w W wn g b t (Word.empty_sep K) h
  rw [Word.empty_mass] at x
  have lin (v : Tree K) {U V : Type} [Fintype U] [Fintype V] (L : Word K U V) :
      v.collect w W g L = exp (lam*size w)*v.collect w W (fun P => P.contribution w) L := by
    induction v generalizing U V with
    | done => rfl
    | omitLeaf => simp [Tree.collect]
    | ask S l m r il im ir =>
      rw [Tree.collect,Tree.collect,il,im,ir]
      ring
  rw [lin] at x
  exact le_of_mul_le_mul_left (x.trans_eq (mul_one _).symm) (exp_pos _)

#print axioms Word.leaf_bound
#print axioms Tree.information
end
end Aloha.Reference
