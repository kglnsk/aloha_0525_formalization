import SlotScore

/-! Sum the one-step scores through a deterministic horizon.
Unfinished paths are bounded from below before they are discarded. -/
namespace Aloha.Reference
open Finset Poisson Price Normal Real
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] [Fintype I] {w : K → ℝ}
    {P : Word K J I} {S : Finset K}

namespace Word
omit [Fintype J] [Fintype I] in
theorem integral_eq {f g : Multiset K → ℝ} (P : Word K J I) (w : K → ℝ)
    (h : ∀ x, P.TrueWord x → f x = g x) : P.integral w f = P.integral w g := by
  unfold integral
  congr 2
  funext x
  by_cases q : P.TrueWord x
  · rw [h x q]
  simp [ind,q]

theorem balance [Schedule] (wn : 0 ≤ w) (h : P.Fresh S) :
    (P.next₀ w S).value w+(P.next₁ w S).value w+(P.next₂ w S).value w =
      P.value w+P.integral w (P.stepScore w S) := by
  let f := fun x => P.score w x + P.stepScore w S x
  have b := P.score_bdd w
  have z := P.step_bdd w S
  unfold value
  rw [integral_eq _ _ (g:=f) (fun _ q => (path₀ h q).2),
    integral_eq _ _ (g:=f) (fun _ q => (path₁ q).2),
    integral_eq _ _ (g:=f) (fun _ q => (path₂ h q).2), ← integral_plus P w wn b z]
  exact P.conservation w wn (b.add z) _ _ _ _

def Lower (P : Word K J I) (w : K → ℝ) (r : ℝ) :=
  ∀ x, P.TrueWord x → -r ≤ P.score w x

theorem lower_average (wn : 0 ≤ w) {r : ℝ} (h : P.Lower w r) :
    -r*P.probability w ≤ P.value w := by
  rw [← P.integral_const w (-r),value,integral,integral]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply U_mono wn ((Bdd.indicator _).mul (bdd_const _))
    ((Bdd.indicator _).mul (P.score_bdd w))
  intro x _
  by_cases q : P.TrueWord x
  · exact mul_le_mul_of_nonneg_left (h x q) (ind_nn _ x)
  simp [ind,q]

theorem branch_lower [Schedule] (wn : 0 ≤ w) {r : ℝ} (h : P.Lower w r) (s : P.Fresh S) :
    (P.next₀ w S).Lower w (r+1) ∧ (P.next₁ w S).Lower w (r+1) ∧ (P.next₂ w S).Lower w (r+1) := by
  refine ⟨fun x p => ?_,fun x p => ?_,fun x p => ?_⟩
  · obtain ⟨q,e⟩ := path₀ s p
    linarith only [e,h x q,P.step_floor wn S x]
  · obtain ⟨q,e⟩ := path₁ p
    linarith only [e,h x q,P.step_floor wn S x]
  · obtain ⟨q,e⟩ := path₂ s p
    linarith only [e,h x q,P.step_floor wn S x]

theorem empty_score (w : K → ℝ) : (empty K).score w = fun _ => 0 := by
  funext x
  simp [empty,score,information,cleared,part_size]

end Word

namespace Tree
def atMost : Tree K → ℕ → Prop
  | .omitLeaf, _ => True
  | .done, _ => True
  | .ask .., 0 => False
  | .ask _ l m r, n+1 => l.atMost n ∧ m.atMost n ∧ r.atMost n

variable [Schedule]

/-- At each internal node, charge a chosen integral over the true
configuration on that prefix. No conditional normalization is needed. -/
def charge (w : K → ℝ) (g : ∀ {J I : Type} [Fintype J] [Fintype I], Word K J I → Finset K → ℝ) :
    Tree K → ∀ {J I : Type} [Fintype J] [Fintype I], Word K J I → ℝ
  | .omitLeaf, _, _, _, _, _ => 0
  | .done, _, _, _, _, _ => 0
  | .ask S l m r, _, _, _, _, P =>
    g P S + l.charge w g (P.next₀ w S)+m.charge w g (P.next₁ w S)+r.charge w g (P.next₂ w S)

def raw (w : K → ℝ) (t : Tree K) (P : Word K J I) :=
  t.charge w (fun L S => L.integral w (L.stepScore w S)) P

def time (w : K → ℝ) (t : Tree K) :=
  t.charge w (fun L _ => L.probability w) (Word.empty K)

theorem truncated (wn : 0 ≤ w) {n : ℕ} (t : Tree K) (d : t.atMost n)
    (legalTree : t.legal w actualWeights P) {a : ℝ} (p : P.Lower w a) :
    t.collect w actualWeights (fun R => R.value w) P ≤
      P.value w + t.raw w P + (a+n)*(P.probability w -
        t.collect w actualWeights (fun R => R.probability w) P) := by
  induction t generalizing J I a n with
  | omitLeaf =>
    simp only [collect,raw,charge,add_zero,sub_zero]
    linarith only [P.lower_average wn p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (P.probability_nn wn)]
  | done =>
    simp only [collect,raw,charge,sub_self,mul_zero,add_zero,le_refl]
  | ask S l m r il im ir =>
    cases n with
    | zero => exact False.elim d
    | succ n =>
      obtain ⟨dl,dm,dr⟩ := d
      rw [legal] at legalTree
      obtain ⟨q,g,u,v⟩ := legalTree
      obtain ⟨z,o,t⟩ := Word.branch_lower wn p q
      have A := il dl g z
      have B := im dm u o
      have C := ir dr v t
      have H := Word.balance wn q
      have M : (P.next₀ w S).probability w + (P.next₁ w S).probability w +
          (P.next₂ w S).probability w = P.probability w :=
        P.conservation w wn (bdd_const 1) _ _ _ _
      rw [collect,collect,raw,charge,Nat.cast_succ]
      simp only [Word.next₀,Word.next₁,Word.next₂,raw] at A B C H M ⊢
      linarith only [A,B,C,H,congrArg (fun r => (a+1+n)*r) M]

theorem score_horizon (wn : 0 ≤ w) {n : ℕ} {t : Tree K} (d : t.atMost n)
    (l : t.legal w actualWeights (Word.empty K)) :
    t.score w actualWeights ≤ t.raw w (Word.empty K)+n*(1-t.p w actualWeights) := by
  have z : (Word.empty K).Lower w 0 := by
    intro x _
    rw [Word.empty_score]
    simp
  have h := truncated wn t d l z
  have e : (Word.empty K).value w = 0 := by
    rw [Word.value,Word.empty_score,Word.integral_const,zero_mul]
  have p : (Word.empty K).probability w = 1 := by
    rw [Word.probability,Word.initial,U_const,one_mul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne']
  rw [e,p,zero_add,zero_add] at h
  exact h

#print axioms score_horizon
end Tree
end
end Aloha.Reference
