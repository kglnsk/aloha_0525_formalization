import HitBounds

/-! Splitting at E for an arbitrary window. -/
namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] (P : Window K I) {w : K → ℝ} {a b h : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

theorem split_bill (wn : 0 ≤ w) (l : len w P.E = b) (bf : Bdd f) :
    U w (P.net fun x => f x-P.born w x) =
      U w (hit P.E f) - birth b/2 + U (outside w (· ∈ P.E)) (P.net f) := by
  rw [P.deduct w wn bf,partition_E wn P.E (P.net_bdd bf),l,add_sub_right_comm]
  have e : (fun x => ind (meets P.E) x * P.net f x) = hit P.E f := by
    funext x
    by_cases q : meets P.E x
    · rw [hit,P.net_eq (P.includes q)]
    simp [hit,ind,q]
  rw [e]

def NoExcess (w : K → ℝ) (f : Multiset K → ℝ) :=
  ∀ x, lives w x → ¬meets P.E x → P.accepts x → f x ≤ 0

theorem away_nonpos (wn : 0 ≤ w) (bf : Bdd f) (p : P.NoExcess w f) :
    U (outside w (· ∈ P.E)) (P.net f) ≤ 0 := by
  apply (U_mono (outside_nn wn _) (P.net_bdd bf) (bdd_const 0) ?_).trans_eq
  · rw [U_const,zero_mul]
  intro x l
  by_cases q : P.accepts x
  · rw [P.net_eq q]
    exact p x (outside_live l) (fun ⟨k,g,e⟩ => outside_avoids l k g e) q
  exact (P.net_zero q _).le

structure OneCap (w : K → ℝ) (f : Multiset K → ℝ) (a b h : ℝ) (n : Profile) : Prop where
  tail : HitTail w P.E f a h
  lines : ∀ k ∈ P.E, w k ≠ 0 → OneLine w P.E f a b h n k
  joint : PairLimit w P.E f h 0
  away : P.NoExcess w f

theorem first_case (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w P.E = b)
    (p : Prices a h n) (m : Mixed a b h n) (bf : Bdd f) (q : P.OneCap w f a b h n) :
    U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  rw [P.split_bill wn l bf]
  exact add_nonpos (one_group wn ap eq l p m bf q.tail q.lines q.joint)
    (P.away_nonpos wn bf q.away)

#print axioms first_case
end
end Aloha.Window
