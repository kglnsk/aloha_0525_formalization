import EntropyMean

/-! Forgetting the clock times leaves exactly the same two-choice
experiment for every n≥1, with activation probability p(a). -/
namespace Aloha.Info
open Finset Clock Discrete Bits Real
open scoped Classical
noncomputable section

variable {J I K : Type} {n : ℕ}

def onOff : Option (Fin n) → Option (Fin 1)
  | none => none
  | some _ => some 0

def shrink (z : Trial K n) : Trial K 1 := (z.1,onOff z.2)

theorem shrink_pick (z : Trial K n) (x : K) (e : Bool) :
    pick x (shrink z) e = pick x z e := by
  obtain ⟨k,_|r⟩ := z <;> simp [pick,shrink,onOff]

theorem onOff_mass (a : ℝ) (hn : 0 < n) (v : Option (Fin 1)) :
    pr (weight a) (fun h : Option (Fin n) => onOff h = v) = weight a v := by
  rw [pr_ite,Fintype.sum_option]
  cases v with
  | none => simp [onOff,weight]
  | some k =>
    rw [Subsingleton.elim k 0]
    have h := total_on a (show 0 < 1 by decide)
    rw [Fin.sum_univ_one] at h
    simpa [onOff,weight,← h] using total_on a hn

namespace Cells
variable [Fintype J] [Fintype K] (C : Cells J I K)

theorem shrink_mass (hn : 0 < n) (j : J) (z : Trial K 1) :
    pr (C.draw n j) (fun w => shrink w = z) = C.draw 1 j z := by
  obtain ⟨k,h⟩ := z
  have eq (w : Trial K n) : shrink w = (k,h) ↔ w.1 = k ∧ onOff w.2 = h := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  rw [pr_iff eq]
  unfold draw
  rw [pair (C.loc j) (weight (C.a j)) (fun l => l=k) (fun w : Option (Fin n) => onOff w = h),
    onOff_mass _ hn,pr_ite]
  simp

theorem shrink_set (x : J → K) (s : J → Trial K n) :
    C.labelSet (x,fun j => shrink (s j)) = C.labelSet (x,s) := by
  have eq : C.tests x (fun j => shrink (s j)) = C.tests x s := by
    funext i j e
    simp [tests,shrink_pick]
  exact congrArg feasible eq

theorem possible (hn : 0 < n) : C.possibleMass n = C.possibleMass 1 := by
  unfold possibleMass
  simp only [pr_ite,Fintype.sum_prod_type,prob,law]
  refine sum_congr rfl fun x _ => ?_
  let g := fun t : J → Trial K 1 => if (C.labelSet (x,t)).Nonempty then joint C.loc x else 0
  have p := push_joint (f:=fun _ => shrink) (C.shrink_mass hn) g
  simp only [g,shrink_set,mul_ite,mul_zero] at p
  simpa only [mul_comm (joint C.loc x)] using p

#print axioms possible
end Cells
end
end Aloha.Info
