import TreeRecord

/-! Add a statistic along the actually visited path. The same
recursion is used for labelled and unlabelled configurations. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}

abbrev NodeStat (K X : Type) := ∀ {J I : Type}, Word K J I → Tape K → ℕ → X → ℝ

def visit (w : K → ℝ) (cfg : X → Multiset K) (pay : NodeStat K X) :
    Tree K → ∀ {J I : Type}, Word K J I → Tape K → ℕ → X → ℝ
  | .omitLeaf, _, _, _, _, _ => fun _ => 0
  | .done, _, _, _, _, _ => fun _ => 0
  | .ask S l m r, _, _, W, D, t => fun x =>
    let E := D.record t S False
    pay W E t x +
      byCount (l.visit w cfg pay (W.next₀ w S) E (t+1) x)
        (m.visit w cfg pay (W.next₁ w S) E (t+1) x)
        (r.visit w cfg pay (W.next₂ w S) (D.record t S True) (t+1) x)
        (Poisson.count S (cfg x))

def nodeCost (wn : 0 ≤ w) : NodeStat K (Multiset K) :=
  fun W D t => D.compensated t wn W

def nodeRaw (w : K → ℝ) : NodeStat K (Multiset K) :=
  fun W D t x => W.stepScore w (D.ask t) x - M

abbrev total (wn : 0 ≤ w) (T : Tree K) (W : Word K J I) (D : Tape K) (t : ℕ) :=
  T.visit w id (nodeCost wn) W D t

abbrev rawExcess (w : K → ℝ) (T : Tree K) (W : Word K J I) (D : Tape K) (t : ℕ) :=
  T.visit w id (nodeRaw w) W D t

theorem visit_bdd {cfg : X → Multiset K} {pay : NodeStat K X}
    (b : ∀ {J I : Type} {W : Word K J I} {D : Tape K} {t : ℕ} {S : Finset K},
      D.Prefix t W → W.Fresh S → Bdd (pay W (D.record t S False) t))
    (p : D.Prefix t W) (h : T.legal w actualWeights W) : Bdd (T.visit w cfg pay W D t) := by
  induction T generalizing J I D t with
  | omitLeaf => exact bdd_const _
  | done => exact bdd_const _
  | ask S l m r il im ir =>
    obtain ⟨f,a,q,y⟩ := h
    exact (b p f).add ((il (p.quiet f w) a).ite
      ((im (p.deliver f w) q).ite (ir (p.collide f w) y)
        (fun x => Poisson.count S (cfg x) = 1)) (fun x => Poisson.count S (cfg x) = 0))

theorem total_bdd (wn : 0 ≤ w) (p : D.Prefix t W) (h : T.legal w actualWeights W) :
    Bdd (T.total wn W D t) :=
  visit_bdd (pay:=nodeCost wn) (fun u f => Tape.compensated_bdd (u.clean f False) wn _) p h

theorem rawExcess_bdd (p : D.Prefix t W) (h : T.legal w actualWeights W) :
    Bdd (T.rawExcess w W D t) :=
  visit_bdd (pay:=nodeRaw w) (fun {_ _ Q _ _ _} _ _ =>
    (Q.step_bdd w _).sub (bdd_const _)) p h

#print axioms total_bdd
#print axioms rawExcess_bdd
end
end Aloha.Reference.Tree
