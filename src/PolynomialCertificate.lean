import AllPanels
import BernProgramProof
import EndpointTests

/-! A certified continuum test for every polynomial on every panel
of the witness. The sign is checked on the closed square x,v ∈ [0,1]. -/
namespace Aloha.Tests
open Numeric Bern Bern.Expr
noncomputable section

def OK (x v : ℝ) (e : Expr) := eval x v e ≤ 0
def All (x v : ℝ) (L : List Expr) := ∀ e ∈ L, OK x v e

theorem scalarPolynomials {g : Panel} (p : g ∈ gaps)
    {x v : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    All x v (tests g) :=
  fun _ h => allCertified (passed p) x0 x1 v0 v1 h

theorem parts {g : Panel} (p : g ∈ gaps) {x v : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    All x v (controls g) ∧ OK x v (free g) ∧ All x v (byBirth g (b g)) ∧
    (cap < right g → All x v (byBirth g (num (cap^2/right g)))) := by
  have H := scalarPolynomials p x0 x1 v0 v1
  unfold All tests at H
  refine ⟨fun _ h => H _ (by simp [h]),H _ (by simp),fun _ h => H _ (by simp [h]),?_⟩
  intro l e hd
  apply H
  simp [not_le.mpr l,hd]

#print axioms scalarPolynomials
end
end Aloha.Tests
