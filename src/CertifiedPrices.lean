import PriceCriteria
import RealMesh
import CheckedRows
import TailRows

/-! Matrix bounds for the regular and special orders of the checked witness.
For an overlap w in [0,a], the interpolation coordinate is v=w/a. -/
namespace Aloha.Pricing
open Numeric Matrix
noncomputable section

theorem certifyNode {n : Node} (h : valid n = true) : Certified (profile n) :=
  ⟨basic h,fun b r _ _ v0 v1 hm => nodeDegrees h b r v0 v1 hm⟩

theorem certifyPanel {l r : Node} (p : (l,r) ∈ panels) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Certified (segment (profile l) (profile r) t) := by
  obtain ⟨hl,hr⟩ := memPair p
  have x := validNode hl
  have y := validNode hr
  exact ⟨(basic x).mix (basic y) t0 t1,fun b j _ _ u v h => panelDegrees x y t0 t1 b j u v h⟩

theorem allInterior {a : ℝ} (lo : 1/20000 ≤ a) (hi : a ≤ 7) :
    ∃ n : Profile, n.a = a ∧ Certified n := by
  obtain ⟨l,r,t,p,z,o,e⟩ := cover lo hi
  exact ⟨_,e.symm,certifyPanel p z o⟩

/-- At the shared endpoints this convention chooses a mesh row. -/
def Selected (a : ℝ) (n : Profile) :=
  (a < 1/20000 ∧ n = profile tiny) ∨ (7 < a ∧ n = profile large) ∨
    (∃ l r t, (l,r) ∈ panels ∧ 0 ≤ t ∧ t ≤ 1 ∧ n = segment (profile l) (profile r) t ∧ n.a = a)

theorem allLengths (a : ℝ) : ∃ n, Selected a n ∧ Certified n := by
  by_cases lo : a < 1/20000
  · exact ⟨_,.inl ⟨lo,rfl⟩,certifyNode tinyValid⟩
  by_cases hi : 7 < a
  · exact ⟨_,.inr (.inl ⟨hi,rfl⟩),certifyNode largeValid⟩
  obtain ⟨l,r,t,p,z,o,e⟩ := cover (le_of_not_gt lo) (le_of_not_gt hi)
  exact ⟨_,.inr (.inr ⟨l,r,t,p,z,o,rfl,e.symm⟩),certifyPanel p z o⟩

/-- All lengths, both branches and partner types, every overlap, and
all possible degrees, including zero and degrees above the finite table. -/
theorem witnessMatrices (a : ℝ) (ap : 0 < a) :
    ∃ n, Selected a n ∧ Basic n ∧ ∀ (b r : Bool) (w m : ℝ),
      0 ≤ w → w ≤ a → Graph.Grid m → Matrices b r m (prices n b (w/a)) := by
  obtain ⟨n,s,c⟩ := allLengths a
  exact ⟨n,s,c.basic,fun b r _ _ lo hi g =>
    c.matrices b r (div_nonneg lo ap.le) ((div_le_one ap).mpr hi) g⟩

#print axioms certifyPanel
#print axioms allLengths
#print axioms witnessMatrices
end
end Aloha.Pricing
