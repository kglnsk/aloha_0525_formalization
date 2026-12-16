import PublicWord

/-! Any finite subtree of a deterministic ternary protocol. Leaves may
be omitted. The remaining terminal leaves must have covered every
positive-length atom and each success cell has positive length. -/
namespace Aloha.Reference
open Finset Poisson Normal Real
open scoped Classical
noncomputable section

variable {K J I : Type}

namespace Word
def empty (K : Type) : Word K Empty Empty := ⟨∅,Empty.elim,Empty.elim,0⟩
variable (P : Word K J I)
def Separated : Prop :=
  (∀ j, Disjoint P.idle (P.success j)) ∧ ∀ j l : J, j ≠ l → Disjoint (P.success j) (P.success l)
def Over (w : K → ℝ) [Fintype K] : Prop :=
  (∀ k, w k ≠ 0 → k ∈ P.idle ∨ ∃ j, k ∈ P.success j) ∧
  ∀ j, 0 < size (part w (P.success j))

theorem empty_sep (K : Type) : (empty K).Separated :=
  ⟨fun j => Empty.elim j,fun j => Empty.elim j⟩

theorem sep_idle {S : Finset K} (l : ℝ) (s : P.Separated) (h : P.Fresh S) :
    (P.quiet S l).Separated :=
  ⟨fun j => disjoint_union_left.mpr ⟨s.1 j,h.2 j⟩,s.2⟩

theorem sep_success {S : Finset K} (l : ℝ) (s : P.Separated) (h : P.Fresh S) :
    (P.deliver S l).Separated := by
  constructor
  · rintro (_|j)
    · exact h.1.symm
    exact s.1 j
  · rintro (_|j) (_|k) hn
    · contradiction
    · exact h.2 k
    · exact (h.2 j).symm
    · exact s.2 j k (fun e => hn (congrArg some e))

theorem empty_mass [Fintype K] (w : K → ℝ) : (empty K).mass w = exp (Price.lam*size w) := by
  have e : (empty K).factor w = fun _ => 1 := by
    funext x
    simp [factor,clearedWeight,empty,ind,Cleared,Open,Poisson.count]
  rw [mass,e,U_const,one_mul,rate_size]
end Word

structure Weights where
  u : ℝ → ℝ
  v : ℝ → ℝ
  nul : u 0 = 0 ∧ v 0 = 0

def Weights.z (W : Weights) (a : ℝ) := log (Z a (W.u a) (W.v a) (clock a))

inductive Tree (K : Type) where
  | omitLeaf
  | done
  | ask (S : Finset K) (idle success collision : Tree K)

abbrev Payoff (K : Type) := ∀ {J I : Type} [Fintype J] [Fintype I], Word K J I → ℝ
namespace Tree
variable [Fintype K] (w : K → ℝ) (W : Weights)

def collect (g : Payoff K) :
    Tree K → ∀ {J I : Type} [Fintype J] [Fintype I], Word K J I → ℝ
  | .omitLeaf, _, _, _, _, _ => 0
  | .done, _, _, _, _, P => g P
  | .ask S l m r, _, _, _, _, P =>
    let a := size (part w S)
    l.collect g (P.quiet S (W.u a-W.z a)) +
    m.collect g (P.deliver S (W.v a-W.z a)) +
    r.collect g (P.collide S (-W.z a))

def legal : Tree K → ∀ {J I : Type}, Word K J I → Prop
  | .omitLeaf, _, _, _ => True
  | .done, _, _, P => P.Over w
  | .ask S l m r, _, _, P =>
    let a := size (part w S)
    P.Fresh S ∧ l.legal (P.quiet S (W.u a-W.z a)) ∧
    m.legal (P.deliver S (W.v a-W.z a)) ∧ r.legal (P.collide S (-W.z a))

theorem partial_bound (wn : 0 ≤ w) (g : Payoff K)
    (leaf : ∀ {J I : Type} [Fintype J] [Fintype I] (P : Word K J I),
      P.Separated → P.Over w → g P ≤ P.mass w)
    (t : Tree K) {J I : Type} [Fintype J] [Fintype I] {P : Word K J I}
    (s : P.Separated) (h : t.legal w W P) : t.collect w W g P ≤ P.mass w := by
  induction t generalizing J I with
  | omitLeaf => exact P.mass_nn w wn
  | done => exact leaf P s h
  | ask S l m r L M R =>
    rw [legal] at h
    obtain ⟨q,a,b,c⟩ := h
    exact (add_le_add (add_le_add (L (P.sep_idle _ s q) a)
      (M (P.sep_success _ s q) b)) (R (P:=P.collide S (-W.z (size (part w S)))) s c)).trans
        (P.step w wn S q (W.u (size (part w S))) (W.v (size (part w S))) (by intro e; rw [e]; exact W.nul))

def run (t : Tree K) (g : Payoff K) := t.collect w W g (Word.empty K)

theorem submass (wn : 0 ≤ w) (t : Tree K) (h : t.legal w W (Word.empty K)) :
    t.run w W (fun P => P.mass w) ≤ exp (Price.lam*size w) :=
  (partial_bound w W wn _ (fun _ _ _ => le_rfl) _ (Word.empty_sep K) h).trans_eq (Word.empty_mass w)

#print axioms submass
end Tree
end
end Aloha.Reference
