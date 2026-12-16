import Trial

/-! A disjoint family of rectangular events suffices for a forced bit.
The tags (i,r) record the broken collision and the clock bin. -/
namespace Aloha.Info
open Finset Clock Discrete Bits
open scoped Classical
noncomputable section

def pick {K : Type} {n : ℕ} (x : K) (z : Trial K n) (b : Bool) :=
  if b = true ∧ z.2 ≠ none then z.1 else x

namespace Cells
variable {J I K : Type} [Fintype J] [Fintype K] (C : Cells J I K)
variable {n : ℕ}

def tests (x : J → K) (s : J → Trial K n) (i : I) (j : J) (e : Bool) :=
  C.inside i j (pick (x j) (s j) e)

def order (s : J → Trial K n) (j : J) := time (C.a j) (s j).2
def pinned (x : J → K) (s : J → Trial K n) (j : J) :=
  Forced (feasible (C.tests x s)) (C.order s) (fun _ => false) j

def right (x : J → K) (j : J) (i : I) (r : Fin n) (l : J) (z : Trial K n) :=
  if l = j then C.choose x j z.1 = some i ∧ z.2 = some r
  else if l ∈ (C.race x i).cells then ¬ C.labelled i l (atEnd (C.a j) n (r.val+1)) z
  else True

def succeeds (x : J → K) (j : J) (i : I) (r : Fin n) (s : J → Trial K n) :=
  ∀ l, C.right x j i r l (s l)

variable {C} {x : J → K} {j : J} {i : I} {r : Fin n} {s : J → Trial K n}

theorem feasible_true (C : Cells J I K) (x : J → K) (s : J → Trial K n) :
    (fun _ => false) ∈ feasible (C.tests x s) ↔ C.Good x := by
  simp [feasible_iff,Bits.hits,tests,pick,Good,hits]

theorem own (q : C.succeeds x j i r s) :
    C.choose x j (s j).1 = some i ∧ (s j).2 = some r := by
  simpa [right] using q j

theorem once {i' : I} {r' : Fin n} (q : C.succeeds x j i r s) (p : C.succeeds x j i' r' s) :
    i = i' ∧ r = r' := by
  exact ⟨Option.some.inj ((own q).1.symm.trans (own p).1),Option.some.inj ((own q).2.symm.trans (own p).2)⟩

theorem pins (p : C.succeeds x j i r s) : C.pinned x s j := by
  obtain ⟨qi,qr⟩ := own p
  apply forced (Q:=C.tests x s) i
  · have eq : Bits.hits (C.tests x s i) (flipAt (fun _ => false) j) =
        C.hits (Function.update x j (s j).1) i := by
      ext l
      by_cases v : l = j <;> simp [tests,flipAt,pick,v,qr]
    rw [eq]
    exact chosen qi
  intro l ne a h
  have v : ¬ C.inside i l (x l) := by simpa [tests,pick] using h
  have g : l ∈ (C.race x i).cells := by simp [race,v]
  have e : ¬ C.labelled i l (atEnd (C.a j) n (r.val+1)) (s l) := by
    simpa [right,ne,g] using p l
  have h' : time (C.a l) (s l).2 ≤ atEnd (C.a j) n (r.val+1) := by
    simpa [order,qr,time] using a
  intro w
  by_cases z : (s l).2 = none
  · exact v (by simpa [tests,pick,z] using w)
  · exact e ⟨by simpa [tests,pick,z] using w,z,h'⟩

theorem covered [Fintype I] (C : Cells J I K) (x : J → K) (j : J) (n : ℕ) :
    (∑ i, ∑ r : Fin n, pr (C.law n) (C.succeeds x j i r)) ≤
      pr (C.law n) (fun s => C.pinned x s j) := by
  rw [← Fintype.sum_prod_type
    (fun p : I × Fin n => pr (C.law n) (C.succeeds x j p.1 p.2))]
  exact combine (P:=fun p : I × Fin n => C.succeeds x j p.1 p.2) C.law_nn
    (fun _ _ h => pins h) (fun _ _ _ l r => Prod.ext (once l r).1 (once l r).2)

#print axioms pins
#print axioms covered
end Cells
end
end Aloha.Info
