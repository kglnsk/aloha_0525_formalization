import Stopping

/-! Evaluation of a finite tree on a fixed multiset of packets.
A query uses only the public branch. The two parameters pay for
visited queries and completed leaves respectively. -/
namespace Aloha.Reference
open Finset Poisson Real
open scoped Classical
noncomputable section
variable {K J I : Type}

namespace Tree

def evalPath (c d : ℝ) : Tree K → Multiset K → ℝ
  | .omitLeaf, _ => 0
  | .done, _ => d
  | .ask S l m r, x =>
    c + byCount (l.evalPath c d x) (m.evalPath c d x) (r.evalPath c d x) (Poisson.count S x)

def finished (t : Tree K) := t.evalPath 0 1
def cost (t : Tree K) := t.evalPath 1 0

theorem path_bdd (c d : ℝ) (t : Tree K) : Bdd (t.evalPath c d) := by
  induction t with
  | omitLeaf => exact bdd_const _
  | done => exact bdd_const _
  | ask S l m r il im ir =>
    exact (bdd_const c).add (il.ite (im.ite ir (fun x => Poisson.count S x = 1))
      (fun x => Poisson.count S x = 0))

variable [Fintype K] {w : K → ℝ}

variable [Schedule]

theorem branch_integral (wn : 0 ≤ w) {f g h : Multiset K → ℝ}
    (a : Bdd f) (b : Bdd g) (e : Bdd h) (P : Word K J I) (S : Finset K) :
    P.integral w (fun x => byCount (f x) (g x) (h x) (Poisson.count S x)) =
      (P.next₀ w S).integral w f+(P.next₁ w S).integral w g+(P.next₂ w S).integral w h := by
  let F := fun x => byCount (f x) (g x) (h x) (Poisson.count S x)
  have bd : Bdd F := a.ite (b.ite e (fun x => Poisson.count S x = 1)) (fun x => Poisson.count S x = 0)
  rw [← P.conservation w wn bd S (actualWeights.u (size (part w S))-actualWeights.z (size (part w S)))
    (actualWeights.v (size (part w S))-actualWeights.z (size (part w S)))
    (-actualWeights.z (size (part w S)))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Word.integral_eq _ _ ?_)
    (Word.integral_eq _ _ ?_)) (Word.integral_eq _ _ ?_)
  · intro x q
    simp [F,byCount,((P.true_quiet _ _ _).mp q).2]
  · intro x q
    simp [F,byCount,((P.true_delivery _ _ _).mp q).2]
  · intro x q
    have r := ((P.true_collision _ _ _).mp q).2
    exact (if_neg (by omega : Poisson.count S x ≠ 0)).trans
      (if_neg (by omega : Poisson.count S x ≠ 1))

theorem eval_mean (wn : 0 ≤ w) (c d : ℝ) (t : Tree K) [Fintype J] [Fintype I] (P : Word K J I) :
    P.integral w (t.evalPath c d) = c*t.charge w (fun Q _ => Q.probability w) P +
      d*t.collect w actualWeights (fun Q => Q.probability w) P := by
  induction t generalizing J I with
  | omitLeaf =>
    change P.integral w (fun _ => 0) = c*0+d*0
    rw [Word.integral_const]
    ring
  | done =>
    change P.integral w (fun _ => d) = c*0+d*P.probability w
    rw [Word.integral_const]
    ring
  | ask S l m r il im ir =>
    have b : Bdd (fun x => byCount (l.evalPath c d x) (m.evalPath c d x) (r.evalPath c d x) (Poisson.count S x)) := (l.path_bdd c d).ite
      ((m.path_bdd c d).ite (r.path_bdd c d) (fun x => Poisson.count S x = 1))
      (fun x => Poisson.count S x = 0)
    change P.integral w (fun x => c+byCount (l.evalPath c d x) (m.evalPath c d x)
      (r.evalPath c d x) (Poisson.count S x)) = _
    rw [P.integral_plus w wn (bdd_const c) b,Word.integral_const,
      branch_integral wn (l.path_bdd c d) (m.path_bdd c d) (r.path_bdd c d),
      il,im,ir,charge,collect]
    simp only [Word.next₀,Word.next₁,Word.next₂]
    ring

theorem time_eq (wn : 0 ≤ w) (t : Tree K) :
    t.time w = exp (-size w)*U w t.cost := by
  simpa only [Word.initial,time,cost,p,run,finished,one_mul,zero_mul,add_zero] using
    (t.eval_mean wn 1 0 (Word.empty K)).symm

theorem p_eq (wn : 0 ≤ w) (t : Tree K) :
    t.p w actualWeights = exp (-size w)*U w t.finished := by
  simpa only [Word.initial,time,cost,p,run,finished,one_mul,zero_mul,zero_add] using
    (t.eval_mean wn 0 1 (Word.empty K)).symm

#print axioms p_eq
#print axioms time_eq
end Tree
end
end Aloha.Reference
