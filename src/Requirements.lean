import VolTools

/-! Exterior counts determine all remaining requirements inside
the query. The singleton support is empty when a previous query
is empty on the exterior. -/
namespace Aloha
open Geometry Finset Poisson
open scoped Classical
noncomputable section

structure Window (K I : Type) where
  old : I → Finset K
  extCount : I → ℕ

namespace Window
variable {K I : Type} (P : Window K I)

def accepts (x : Multiset K) := ∀ i, 2 ≤ P.extCount i + Poisson.count (P.old i) x
def unrestricted := ∀ i, 2 ≤ P.extCount i
def emptyOld := ∃ i, P.extCount i = 0

theorem up : Up P.accepts := by
  intro x y g i
  rw [count_add]
  have := g i
  omega

theorem idle : P.accepts 0 ↔ P.unrestricted := by simp [accepts,unrestricted]

theorem free (p : P.unrestricted) (x : Multiset K) : P.accepts x := by
  simpa only [zero_add] using P.up 0 x (P.idle.mpr p)

theorem at_one (k : K) :
    P.accepts {k} ↔ ¬P.emptyOld ∧ ∀ i, P.extCount i = 1 → k ∈ P.old i := by
  change P.accepts (k ::ₘ 0) ↔ _
  simp only [accepts,count_one,count_zero,zero_add,emptyOld,not_exists]
  exact ⟨fun h => ⟨fun i => by have := h i; split at this <;> omega,
    fun i q => by have := h i; grind⟩,fun ⟨p,h⟩ i => by
      have := p i
      have e := h i
      grind⟩

theorem at_two (k z : K) :
    P.accepts (k ::ₘ {z}) ↔
      (∀ i, P.extCount i = 0 → k ∈ P.old i ∧ z ∈ P.old i) ∧
      (∀ i, P.extCount i = 1 → k ∈ P.old i ∨ z ∈ P.old i) := by
  change P.accepts (k ::ₘ z ::ₘ 0) ↔ _
  simp only [accepts,count_one,count_zero,zero_add]
  constructor
  · intro h
    constructor <;> intro i v <;> have := h i <;> grind
  rintro ⟨h,g⟩ i
  have := h i
  have := g i
  grind

/-- Deleting a participant leaves all old collisions valid exactly
when no old collision containing this packet had multiplicity two. -/
theorem deletable (k : K) (x : Multiset K) (g : P.accepts (k ::ₘ x)) :
    P.accepts x ↔ ∀ i, k ∈ P.old i →
      P.extCount i + Poisson.count (P.old i) (k ::ₘ x) ≠ 2 := by
  constructor
  · intro a i p
    have := a i
    rw [count_one,if_pos p]
    omega
  intro b i
  have t := g i
  rw [count_one] at t
  split at t
  · rename_i u
    have e := b i u
    rw [count_one,if_pos u] at e
    omega
  omega

def net (f : Multiset K → ℝ) (x : Multiset K) := ind P.accepts x*f x

theorem net_bdd {f : Multiset K → ℝ} (p : Bdd f) : Bdd (P.net f) := (Bdd.indicator _).mul p

theorem net_eq {x : Multiset K} (p : P.accepts x) (f : Multiset K → ℝ) :
    P.net f x = f x := by simp [net,ind,p]

theorem net_zero {x : Multiset K} (p : ¬P.accepts x) (f : Multiset K → ℝ) :
    P.net f x = 0 := by simp [net,ind,p]

variable [Fintype K]

def E := univ.filter (fun k => P.accepts {k})
def core := univ.filter (fun k => ∀ i, P.extCount i = 0 → k ∈ P.old i)

theorem memE {k : K} : k ∈ P.E ↔ P.accepts {k} := by simp [E]
theorem memCore {k : K} : k ∈ P.core ↔ ∀ i, P.extCount i = 0 → k ∈ P.old i := by simp [core]

theorem includes {x : Multiset K} (h : meets P.E x) : P.accepts x := by
  obtain ⟨k,p,b⟩ := h
  obtain ⟨y,e⟩ := Multiset.exists_cons_of_mem p
  rw [e,← Multiset.singleton_add]
  exact P.up _ _ (P.memE.mp b)

theorem allE (h : P.unrestricted) : P.E = univ := by
  ext k
  exact P.memE.trans (iff_of_true (P.free h _) (mem_univ _))

theorem noE (h : P.emptyOld) : P.E = ∅ := by
  ext k
  rw [P.memE,P.at_one]
  simp [h]

theorem pair_core {k z : K} (a : P.accepts (k ::ₘ {z})) : k ∈ P.core ∧ z ∈ P.core :=
  ⟨P.memCore.mpr fun i e => ((P.at_two k z).mp a).1 i e |>.1,
   P.memCore.mpr fun i e => ((P.at_two k z).mp a).1 i e |>.2⟩

end Window
end
end Aloha
