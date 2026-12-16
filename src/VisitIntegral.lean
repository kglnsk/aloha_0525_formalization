import Visit

/-! Average over the true word, splitting into its three extensions.
At every depth the sum of compensated integrals is nonpositive. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}

theorem visit_mean (wn : 0 ≤ w) {pay : NodeStat K (Multiset K)}
    (b : Bdd (pay W (D.record t S False) t))
    (l : Bdd (L.visit w id pay (W.next₀ w S) (D.record t S False) (t+1)))
    (m : Bdd (B.visit w id pay (W.next₁ w S) (D.record t S False) (t+1)))
    (r : Bdd (R.visit w id pay (W.next₂ w S) (D.record t S True) (t+1))) :
    W.integral w ((ask S L B R).visit w id pay W D t) =
      W.integral w (pay W (D.record t S False) t) +
      ((W.next₀ w S).integral w (L.visit w id pay (W.next₀ w S) (D.record t S False) (t+1)) +
       (W.next₁ w S).integral w (B.visit w id pay (W.next₁ w S) (D.record t S False) (t+1)) +
       (W.next₂ w S).integral w (R.visit w id pay (W.next₂ w S) (D.record t S True) (t+1))) := by
  have v := l.ite (m.ite r (fun x => Poisson.count S x = 1)) (fun x => Poisson.count S x = 0)
  rw [← branch_integral wn l m r W S]
  exact W.integral_plus w wn b v

theorem total_le (wn : 0 ≤ w) (p : D.Prefix t W) (h : T.legal w actualWeights W) :
    W.integral w (T.total wn W D t) ≤ 0 := by
  induction T generalizing J I D t with
  | omitLeaf | done =>
    change W.integral w (fun _ => 0) ≤ 0
    rw [Word.integral_const,zero_mul]
  | ask S l m r il im ir =>
    obtain ⟨f,a,q,y⟩ := h
    have d := visit_mean (pay:=nodeCost wn) wn
      (Tape.compensated_bdd (p.clean f False) wn W)
      (total_bdd wn (p.quiet f w) a) (total_bdd wn (p.deliver f w) q)
      (total_bdd wn (p.collide f w) y)
    exact d.trans_le (add_nonpos (p.node_integral f wn)
      (add_nonpos (add_nonpos (il (p.quiet f w) a) (im (p.deliver f w) q)) (ir (p.collide f w) y)))

theorem raw_mean (wn : 0 ≤ w) (p : D.Prefix t W) (h : T.legal w actualWeights W)
    [Fintype J] [Fintype I] :
    W.integral w (T.rawExcess w W D t) =
      T.raw w W - M * T.charge w (fun Q _ => Q.probability w) W := by
  induction T generalizing J I D t with
  | omitLeaf | done =>
    change W.integral w (fun _ => 0) = 0 - M*0
    rw [Word.integral_const]
    ring
  | ask S l m r il im ir =>
    obtain ⟨f,a,q,y⟩ := h
    have d := visit_mean (pay:=nodeRaw w) (S:=S) (D:=D) (t:=t) wn
      ((W.step_bdd w _).sub (bdd_const _))
      (rawExcess_bdd (p.quiet f w) a) (rawExcess_bdd (p.deliver f w) q)
      (rawExcess_bdd (p.collide f w) y)
    apply d.trans
    have v : W.integral w (nodeRaw w W (D.record t S False) t) =
        W.integral w (W.stepScore w S) - M * W.probability w := by
      change W.integral w (fun x => W.stepScore w ((D.record t S False).ask t) x - M) = _
      rw [Tape.record_now,W.integral_minus wn (W.step_bdd w S) (bdd_const _),Word.integral_const]
    rw [v,il (p.quiet f w) a,im (p.deliver f w) q,ir (p.collide f w) y]
    simp only [raw,charge]
    ring

#print axioms total_le
#print axioms raw_mean
end
end Aloha.Reference.Tree
