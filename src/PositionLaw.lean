import PoissonWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Poisson expectations on a finite measure space via the expansion
in the number of unlabelled points. Only cylinder observables are used:
their exact reduction to finite multisets follows by integration. -/
namespace Aloha.Poisson
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
variable {X K : Type} [MeasurableSpace X] (μ : Measure X)

def level : ℕ → (Multiset X → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (∫ x, level n (fun y => f (x ::ₘ y)) ∂μ)/((n:ℝ)+1)

def expect (f : Multiset X → ℝ) :=
  exp (-μ.real Set.univ) * ∑' n, level μ n f

structure Partition (X K : Type) [MeasurableSpace X] where
  tag : X → K
  fiber : ∀ k, MeasurableSet {x | tag x = k}

namespace Partition
variable (P : Partition X K)
def w (k : K) := μ.real {x | P.tag x = k}
theorem nn : 0 ≤ P.w μ := fun _ => measureReal_nonneg
def region (S : Finset K) : Set X := {x | P.tag x ∈ S}
theorem region_meas (S : Finset K) : MeasurableSet (P.region S) := by
  have e : P.region S = ⋃ k ∈ S, {x | P.tag x = k} := by ext x; simp [region]
  rw [e]
  exact MeasurableSet.biUnion S.countable_toSet (fun k _ => P.fiber k)

variable [Fintype K] [IsFiniteMeasure μ]

theorem integrate (f : K → ℝ) :
    (∫ x, f (P.tag x) ∂μ) = ∑ k, P.w μ k*f k := by
  let g := fun k => Set.indicator {x | P.tag x = k} (fun _ => f k)
  have e : (fun x => f (P.tag x)) = fun x => ∑ k, g k x := by
    funext x
    simp [g,Set.indicator]
  rw [e,integral_finsetSum _ (fun k _ => (integrable_const _).indicator (P.fiber k))]
  exact sum_congr rfl fun k _ => integral_indicator_const (f k) (P.fiber k)

theorem mass : size (P.w μ) = μ.real Set.univ := by
  simpa [size,integral_const] using (P.integrate μ (fun _ => 1)).symm

theorem length (S : Finset K) : size (part (P.w μ) S) = μ.real (P.region S) := by
  have e : (fun x => if P.tag x ∈ S then (1:ℝ) else 0) =
      Set.indicator (P.region S) (fun _ => (1:ℝ)) := by funext x; by_cases q : P.tag x ∈ S <;> simp [Set.indicator,region,q]
  have h := P.integrate μ (fun k => if k ∈ S then (1:ℝ) else 0)
  rw [e,integral_indicator_const 1 (P.region_meas S)] at h
  simpa [smul_eq_mul,size,part,mul_ite] using h.symm

theorem level_eq (n : ℕ) (f : Multiset K → ℝ) :
    level μ n (fun x => f (x.map P.tag)) = vol (P.w μ) n f := by
  induction n generalizing f with
  | zero => simp [level,vol]
  | succ n ih =>
    rw [level,vol]
    simp only [Multiset.map_cons]
    have h (x : X) := ih (fun y => f (P.tag x ::ₘ y))
    simp_rw [h]
    rw [P.integrate μ (fun k => vol (P.w μ) n (fun y => f (k ::ₘ y)))]

theorem expectation (f : Multiset K → ℝ) :
    expect μ (fun x => f (x.map P.tag)) = exp (-size (P.w μ))*U (P.w μ) f := by
  simp only [expect,U,level_eq,mass]

omit [Fintype K] [IsFiniteMeasure μ] in
theorem lift {y : Multiset K} (h : lives (P.w μ) y) : ∃ x : Multiset X, x.map P.tag = y := by
  induction y using Multiset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | @cons k y ih =>
    obtain ⟨x,e⟩ := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    have z : ∃ a : X, P.tag a = k := by
      by_contra q
      have u : {x | P.tag x = k} = ∅ := by ext a; exact iff_of_false (fun p => q ⟨a,p⟩) id
      exact h k (Multiset.mem_cons_self _ _) (by rw [w,u,measureReal_empty])
    obtain ⟨a,r⟩ := z
    exact ⟨a ::ₘ x,by rw [Multiset.map_cons,r,e]⟩

#print axioms expectation
end Partition
end
end Aloha.Poisson
