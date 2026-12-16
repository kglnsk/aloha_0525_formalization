import PoissonWindow

/-! A public prefix on a finite partition. J and I index its success
and collision cells. The idle cells may be merged into a single set.
d stores the sum of ℓθ−log Z on all preceding slots. -/
namespace Aloha.Reference
open Finset Poisson Normal Real
open scoped Classical
noncomputable section

structure Word (K J I : Type) where
  idle : Finset K
  success : J → Finset K
  collisions : I → Finset K
  d : ℝ

namespace Word
variable {K J I : Type} (P : Word K J I)

def Fresh (S : Finset K) : Prop := Disjoint S P.idle ∧ ∀ j, Disjoint S (P.success j)
def Open (x : Multiset K) : Prop := ∀ i, 2 ≤ Poisson.count (P.collisions i) x
def Cleared (x : Multiset K) : Prop := Poisson.count P.idle x = 0

def quiet (S : Finset K) (l : ℝ) : Word K J I :=
  ⟨P.idle ∪ S,P.success,P.collisions,P.d+l⟩
def deliver (S : Finset K) (l : ℝ) : Word K (Option J) I :=
  ⟨P.idle,fun j => j.elim S P.success,P.collisions,P.d+l⟩
def collide (S : Finset K) (l : ℝ) : Word K J (Option I) :=
  ⟨P.idle,P.success,fun i => i.elim S P.collisions,P.d+l⟩

theorem increasing : Up P.Open := by
  intro x y g i
  rw [count_add]
  exact (g i).trans (Nat.le_add_right _ _)

theorem idle_iff (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.quiet S l).Cleared x ↔ P.Cleared x ∧ Poisson.count S x = 0 := by
  simp only [Cleared,Poisson.count,quiet,Multiset.card_eq_zero,Multiset.filter_eq_nil,
    mem_union,not_or,forall_and]

theorem collision_iff (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.collide S l).Open x ↔ 2 ≤ Poisson.count S x ∧ P.Open x := by
  simp [Open,collide,Option.forall]

variable [Fintype K] [Fintype J] (w : K → ℝ)

def clearedWeight (x : Multiset K) :=
  exp P.d * ind P.Cleared x *
    ∏ j, kernel (size (part w (P.success j))) (Poisson.count (P.success j) x)
def factor (x : Multiset K) := P.clearedWeight w x * ind P.Open x
def mass := U (rate w) (P.factor w)

theorem cleared_nn (wn : 0 ≤ w) (x : Multiset K) : 0 ≤ P.clearedWeight w x :=
  mul_nonneg (mul_nonneg (exp_pos _).le (ind_nn _ _))
    (prod_nonneg fun _ _ => kernel_nn (size_nn (part_nn wn _)) _)
theorem mass_nn (wn : 0 ≤ w) : 0 ≤ P.mass w :=
  U_nn (rate_nn wn) fun x _ => mul_nonneg (P.cleared_nn w wn x) (ind_nn _ _)

omit [Fintype J] in
theorem prod_bdd {A : Type} {s : Finset J} {g : J → A → ℝ}
    (b : ∀ j, Bdd (g j)) : Bdd (fun x => ∏ j ∈ s, g j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (bdd_const (A:=A) 1)
  | @insert j s hj ih =>
    simp_rw [prod_insert hj]
    exact (b j).mul ih

theorem cleared_bdd : Bdd (P.clearedWeight w) :=
  ((bdd_const _).mul (Bdd.indicator P.Cleared)).mul
    (prod_bdd (fun j => bdd_byCount _ _ _ (Poisson.count (P.success j))))
theorem factor_bdd : Bdd (P.factor w) := (P.cleared_bdd w).mul (Bdd.indicator _)

theorem fixed {S : Finset K} (h : P.Fresh S) (x y : Multiset K) (p : Within S y) :
    P.clearedWeight w (x+y) = P.clearedWeight w x := by
  have t : P.Cleared (x+y) ↔ P.Cleared x := by simp [Cleared,count_add,count_disjoint p h.1]
  have v (j : J) := count_disjoint p (h.2 j)
  simp only [clearedWeight,count_add,v,add_zero,ind,t]

theorem factor_quiet (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.quiet S l).factor w x =
      P.factor w x*(exp l*(if Poisson.count S x = 0 then 1 else 0)) := by
  have h : ind (P.quiet S l).Cleared x =
      ind P.Cleared x*(if Poisson.count S x = 0 then 1 else 0) := by
    unfold ind
    by_cases q : P.Cleared x <;> simp [P.idle_iff,q]
  unfold factor clearedWeight
  rw [h]
  rw [show (P.quiet S l).Open = P.Open by rfl]
  simp only [quiet,exp_add]
  ring

theorem factor_deliver (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.deliver S l).factor w x =
      P.factor w x*(exp l * kernel (size (part w S)) (Poisson.count S x)) := by
  unfold factor clearedWeight
  rw [Fintype.prod_option]
  rw [show (P.deliver S l).Open = P.Open by rfl,show (P.deliver S l).Cleared = P.Cleared by rfl]
  simp only [deliver,Option.elim_none,Option.elim_some,exp_add]
  ring

theorem factor_collide (S : Finset K) (l : ℝ) (x : Multiset K) :
    (P.collide S l).factor w x =
      P.factor w x*(exp l*(if 2 ≤ Poisson.count S x then 1 else 0)) := by
  have h : ind (P.collide S l).Open x =
      ind P.Open x*(if 2 ≤ Poisson.count S x then 1 else 0) := by
    unfold ind
    by_cases q : P.Open x <;> simp [P.collision_iff,q]
  unfold factor clearedWeight
  rw [h]
  rw [show (P.collide S l).Cleared = P.Cleared by rfl]
  simp only [collide,exp_add]
  ring

theorem step (wn : 0 ≤ w) (S : Finset K) (h : P.Fresh S)
    (u v : ℝ) (nul : size (part w S) = 0 → u = 0 ∧ v = 0) :
    let a := size (part w S)
    let L := log (Z a u v (clock a))
    (P.quiet S (u-L)).mass w + (P.deliver S (v-L)).mass w + (P.collide S (-L)).mass w ≤ P.mass w := by
  intro a L
  unfold mass
  have rn := rate_nn wn
  have f := (P.quiet S (u-L)).factor_bdd w
  have g := (P.deliver S (v-L)).factor_bdd w
  have q := (P.collide S (-L)).factor_bdd w
  rw [← U_plus rn f g,← U_plus rn (f.add g) q]
  apply le_trans _ (conditional wn S (P.cleared_bdd w) (P.cleared_nn w wn)
    (P.fixed w h) P.increasing nul)
  apply le_of_eq (U_congr rn _)
  intro x _
  rw [factor_quiet,factor_deliver,factor_collide]
  unfold factor total L a
  ring

#print axioms step
end Word
end
end Aloha.Reference
