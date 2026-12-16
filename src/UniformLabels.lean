import UniformCharges

/-! Only four quantities in the final local comparison depend on
packet names. These uniform bounds do not require a valid trace. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


def labelCost (A : Frame P K t) := A.fixed + A.counterFee + A.provisionAt - A.grossAt

def labelBound (n : Profile) (t : ℕ) := |n.gs| + |n.g0| + |n.g1| + 1 + 1 + t*(2*rho)

theorem labelBound_nn (n : Profile) (t : ℕ) : 0 ≤ labelBound n t := by
  unfold labelBound rho
  positivity

theorem fixed_range (A : Frame P K t) : |A.fixed| ≤ |A.n.gs| + |A.n.g0| + |A.n.g1| := by
  rw [fixed,branch]
  split_ifs <;> try rw [abs_zero]
  all_goals linarith only [abs_nonneg A.n.gs,abs_nonneg A.n.g0,abs_nonneg A.n.g1]

omit [Fintype K] [Fintype P] in
theorem provision_range (A : Frame P K t) : |A.provisionAt| ≤ 1 := by
  have b (a : ℝ) : |initial a| ≤ 1 := by
    have e : upper a ≤ 1 := by
      unfold upper
      split <;> norm_num [beta,mu,nu,phi,Price.J,xi,delta]
    rw [abs_of_nonneg (betaPos.le.trans (initial_range a).1)]
    exact (initial_range a).2.trans e
  rw [provisionAt,provision,allocation]
  split_ifs <;> first | exact b _ | norm_num [cold,cfree,phi,Price.J,xi,delta,beta,mu]

theorem label_range (A : Frame P K t) : |A.labelCost| ≤ labelBound A.n t := by
  have a : |A.counterFee| ≤ 1 := by
    obtain ⟨l,r⟩ := charge_range A.H t
    rw [counterFee,abs_le]
    constructor
    · exact le_trans (by norm_num [eta]) l
    exact le_trans r (by norm_num [eta,psi])
  have b : |A.grossAt| ≤ (t:ℝ)*(2*rho) := by
    rw [abs_of_nonneg (gross_nonneg _ _ _)]
    exact gross_le _ _ _
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (fixed_range A) a)) (provision_range A))) b)

#print axioms label_range

end
end Aloha.Frame
