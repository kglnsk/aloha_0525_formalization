import PathLeaves

/-! Follow the actual answer, carry the signed state to the next
slot and pay the linear residual only if this branch was truncated. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}
variable {P : Type} [Fintype P]

omit [Schedule] in
private theorem compose_step {a s b c u a' b' c' r : ℝ}
    (h : a + s ≤ b + c + u) (g : a' + u ≤ b' + c' + r) :
    a + a' + s ≤ b + b' + (c + c') + r := by linarith only [h,g]

theorem path_bound {n : ℕ} {loc : P → K} (wn : 0 ≤ w)
    (p : D.Prefix t W) (h : T.legal w actualWeights W) (d : T.atMost n)
    (truth : W.TrueWord (cloud univ loc)) (l : lives w (cloud univ loc)) :
    T.rawExcess w W D t (cloud univ loc) + D.state t wn loc ≤
      T.total wn W D t (cloud univ loc) + T.flow wn W D t loc +
      tailRate * (↑(t+n) * (1 - T.finished (cloud univ loc))) := by
  induction T generalizing J I D t n with
  | omitLeaf =>
    simpa only [rawExcess,total,flow,visit,finished,evalPath,zero_add,sub_zero,mul_one]
      using p.unfinished wn truth n
  | done =>
    simpa only [rawExcess,total,flow,visit,finished,evalPath,zero_add,sub_self,mul_zero]
      using p.complete wn truth l h
  | ask S L B R il ib ir =>
    cases n with
    | zero => exact False.elim d
    | succ n =>
      obtain ⟨f,hl,hb,hr⟩ := h
      obtain ⟨dl,db,dr⟩ := d
      simp only [rawExcess,total,flow,visit,finished,evalPath,nodeCost,nodeRaw,nodeFlow,
        id_eq,Tape.record_now,zero_add,byCount,show t+n.succ = t+1+n by omega]
      by_cases z : Poisson.count S (cloud univ loc) = 0
      · simp only [if_pos z]
        exact compose_step (p.one_step f wn truth l (b:=False) (by simp [z]))
          (il (p.quiet f w) hl dl ((W.true_quiet _ _ _).mpr ⟨truth,z⟩))
      simp only [if_neg z]
      by_cases e : Poisson.count S (cloud univ loc) = 1
      · simp only [if_pos e]
        exact compose_step (p.one_step f wn truth l (b:=False) (by simp [e]))
          (ib (p.deliver f w) hb db ((W.true_delivery _ _ _).mpr ⟨truth,e⟩))
      simp only [if_neg e]
      exact compose_step (p.one_step f wn truth l (b:=True) (by simp only [true_iff]; omega))
        (ir (p.collide f w) hr dr ((W.true_collision _ _ _).mpr ⟨truth,by omega⟩))

#print axioms path_bound
end
end Aloha.Reference.Tree
