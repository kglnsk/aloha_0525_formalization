import TerminalGain
import SuccessKernel

/-! Interpretation of the reference kernel by a list of one or two
independent uniform candidates. The one-bin clock has exactly the
required activation mass. -/
namespace Aloha.Info
open Finset Poisson Discrete Clock Reference Normal
open scoped Classical
noncomputable section

abbrev ListCell (K : Type) := K × Trial K 1

variable {J I K : Type}

def bundle (z : ListCell K) : Multiset K :=
  if z.2.2 = none then {z.1} else z.1 ::ₘ {z.2.1}

theorem contains (z : ListCell K) (e : Bool) : {pick z.1 z.2 e} ≤ bundle z := by
  rw [Multiset.singleton_le]
  by_cases q : z.2.2 = none <;> cases e <;> simp [bundle,pick,q]

def unpack : (J → ListCell K) ≃ Sample J K 1 :=
  Equiv.arrowProdEquivProdArrow J (fun _ => K) (fun _ => Trial K 1)

namespace Cells
variable [Fintype K] [Fintype J] (C : Cells J I K)
def both (j : J) (z : ListCell K) := C.loc j z.1*C.draw 1 j z.2
theorem both_nn (j : J) (z : ListCell K) : 0 ≤ C.both j z :=
  mul_nonneg (C.loc_nn j _) (C.draw_nn j _)
theorem both_one (j : J) : ∑ z, C.both j z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [both,← mul_sum,C.draw_one (by decide : 0 < 1),mul_one,loc_one]
theorem prob_both (z : J → ListCell K) : joint C.both z = C.prob (unpack z) := by
  simp [prob,law,joint,both,prod_mul_distrib,unpack,Equiv.arrowProdEquivProdArrow]

theorem local_both (j : J) (f : Multiset K → ℝ) :
    ∑ z, C.both j z * f (bundle z) =
      singletonWeight (C.a j)*onePoint (C.loc j) f +
      chance (C.a j) (clock (C.a j))*twoPoints (C.loc j) f := by
  let a := C.a j
  have on : weight a (some (0 : Fin 1)) = chance a (clock a) := by
    simpa [weight,Fin.sum_univ_one] using total_on a (show 0 < 1 by decide)
  have off : weight a (none : Option (Fin 1)) = singletonWeight a := by
    simp [weight,singletonWeight,chance,mul_comm]
  rw [Fintype.sum_prod_type,onePoint,twoPoints,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Fin.sum_univ_one,both,draw,bundle,if_true,
    reduceCtorEq,if_false,show C.a j = a from rfl,on,off]
  rw [sum_add_distrib]
  have z : (∑ l, C.loc j k*(C.loc j l*singletonWeight a)*f {k}) =
      singletonWeight a*(C.loc j k*f {k}) := by
    rw [← sum_mul,← mul_sum,← sum_mul,C.loc_one]
    ring
  rw [z,mul_sum,mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

#print axioms local_both
end Cells
end
end Aloha.Info
