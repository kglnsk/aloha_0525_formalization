import WindowBound
import PrefixTable

/-! Condition on the actual exterior of the current query. In
particular, the width used in the score at success is the singleton
support of the same window that prices pair creation. -/
namespace Aloha.Reference.Word
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K J I : Type} (P : Word K J I)

def window (y : Multiset K) : Window K I where
  old := P.collisions
  extCount := fun i => Poisson.count (P.collisions i) y

theorem window_open (y x : Multiset K) : (P.window y).accepts x ↔ P.Open (y+x) := by
  simp only [Window.accepts,window,Open,count_add]

variable [Fintype K] (w : K → ℝ) (S : Finset K)

def newPairs (z : Multiset K) := (P.window (before S z)).born (part w S) (after S z)

theorem width_eq (z : Multiset K) :
    P.newWidth w S z = len (part w S) (P.window (before S z)).E := by
  unfold newWidth len
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  rw [mem_filter,Window.memE,window_open,add_comm,Multiset.singleton_add]
  simp [before]

theorem newPairs_bdd : Bdd (P.newPairs w S) := by
  have g : Bdd (fun x : Finset K × (Fin 3) =>
      (x.2.val : ℝ)*Shape.value (len (part w S) x.1) (size (part w S)) 0) :=
    Bdd.finite id (fun x : Finset K × (Fin 3) =>
      (x.2.val : ℝ)*Shape.value (len (part w S) x.1) (size (part w S)) 0)
  obtain ⟨B,h,b⟩ := g
  refine ⟨B,h,fun z => ?_⟩
  rw [newPairs,Window.born]
  split
  · rename_i e
    let T := (P.window (before S z)).E
    have r : Poisson.count T (after S z) < 3 := (count_bound T _).trans_lt (by omega)
    exact b (T,⟨_,r⟩)
  rwa [abs_zero]

theorem window_estimate (wn : 0 ≤ w) (fresh : P.Fresh S) {n : Profile}
    (pr : 0 < size (part w S) → Tests (size (part w S)) n)
    {f : Multiset K → ℝ} (bf : Bdd f)
    (q : ∀ y, lives (outside w (· ∈ S)) y → P.Locked y →
      (P.window y).Caps (part w S) (fun x => f (y+x)) n) :
    P.integral w (fun z => f z-P.newPairs w S z) ≤ 0 := by
  let g := fun y x => f (y+x)-(P.window y).born (part w S) x
  have e : hidden S g = fun z => f z-P.newPairs w S z := by
    funext z
    simp only [hidden,g,split_hidden,newPairs]
  have bg : Bdd (hidden S g) := e.symm ▸ bf.sub (P.newPairs_bdd w S)
  have t := compare (f:=g) (g:=fun _ _ => 0) wn fresh bg (bdd_const 0)
  rw [e,show hidden S (fun _ _ => 0) = (fun _ => 0) from rfl,integral_const,zero_mul] at t
  apply t
  intro y l locked
  have e' : ∀ x, ind P.Open (y+x) = ind (P.window y).accepts x := by simp [ind,window_open]
  simp only [e',mul_zero,U_const,zero_mul]
  exact (P.window y).estimate (part_nn wn _) (bf.comp (y+·)) pr (q y l locked)

#print axioms window_estimate
end
end Aloha.Reference.Word
