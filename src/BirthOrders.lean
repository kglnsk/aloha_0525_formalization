import OrderStep

/-! Ordered expansion of the new-pair price at a public prefix. -/
namespace Aloha
open Geometry Finset Poisson Time Shape
open scoped Classical
noncomputable section

namespace Poisson
variable {K : Type}

theorem pairs_congr {f g : K → K → Multiset K → ℝ} {x : Multiset K}
    (h : ∀ k j y, k ::ₘ j ::ₘ y = x → f k j y = g k j y) :
    pairs f x = pairs g x := by
  apply pick_congr
  intro k hk
  apply pick_congr
  intro j hj
  apply h
  rw [Multiset.cons_erase hj,Multiset.cons_erase hk]

theorem pairs_add (f g : K → K → Multiset K → ℝ) (x : Multiset K) :
    pairs (fun k j y => f k j y+g k j y) x = pairs f x+pairs g x := by
  rw [pairs,pairs,pairs,← pick_add]
  exact pick_congr fun k _ => pick_add (f k) (g k) _

@[simp] theorem pick_nil (x : Multiset K) : pick (fun _ _ => 0) x = 0 := by
  rw [pick_constant,mul_zero]

@[simp] theorem pairs_nil (x : Multiset K) : pairs (fun _ _ _ => 0) x = 0 := by
  have g : pick (fun (_ : K) _ => 0) = (fun _ => 0) := funext pick_nil
  rw [pairs]
  simp only [g]

theorem pairs_two (f : K → K → Multiset K → ℝ) (k l : K) :
    pairs f (k ::ₘ {l}) = f k l 0 + f l k 0 := by
  change pairs f (k ::ₘ l ::ₘ 0) = _
  rw [pairs,pick_cons,pick_cons,pick_cons,pick_zero,pick_zero,pick_cons,pick_zero]
  ring

end Poisson
namespace Window
variable {K I : Type} [Fintype K] (P : Window K I) (w : K → ℝ)

def birthOrder (_ l : K) (x : Multiset K) :=
  if x = 0 ∧ P.accepts {l} then value (len w P.E) (size w) 0 else 0

theorem ordered_birth (z : Multiset K) : P.born w z = pairs (P.birthOrder w) z := by
  by_cases e : z.card = 2
  · obtain ⟨k,l,rfl⟩ := Multiset.card_eq_two.mp e
    change P.born w (k ::ₘ {l}) = pairs (P.birthOrder w) (k ::ₘ {l})
    rw [P.born_two,pairs_two]
    simp [birthOrder]
  rw [born,if_neg e,← pairs_nil z]
  apply pairs_congr
  intro k j y a
  have v : y ≠ 0 := by
    rintro rfl
    apply e
    rw [← a]
    simp
  simp [birthOrder,v]

end Window
namespace Reference.Word
variable {K I J : Type} [Fintype K] (P : Word K J I) (w : K → ℝ) (S : Finset K)

theorem birth_orders (z : Multiset K) : P.newPairs w S z =
    pairs (fun k l x => if k ∈ S ∧ l ∈ S then
      (P.window (before S x)).birthOrder (part w S) k l (after S x) else 0) z := by
  rw [newPairs,Window.ordered_birth]
  exact hidden_pairs S (fun y => (P.window y).birthOrder (part w S)) z

end Reference.Word
end
end Aloha
