import FirstCase
import BothMeet

/-! No independently supplied volume or length conditions for the two
classes. The same D and R govern all continuations and all mixed pairs. -/
namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] (P : Window K I) {w : K → ℝ} {a b h : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

structure TwoCap (w : K → ℝ) (D R : Finset K) (f : Multiset K → ℝ)
    (a b h : ℝ) (n : Profile) : Prop where
  shape : Classes P.E D R
  meet : MeetCap w P.E D R f a b (len w D) (len w R) h n
  away : BothCap (outside w (· ∈ P.E)) D R (P.net f) a b (len w D) (len w R) h n

theorem two_case (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w P.E = b)
    (pr : Prices a h n) (m : Mixed a b h n) (bf : Bdd f) {D R : Finset K}
    (cap : P.TwoCap w D R f a b h n) : U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  rw [P.split_bill wn l bf]
  have z := cap.shape
  have t := both_meet wn ap eq l rfl rfl z pr bf cap.meet
  have v := both_away (outside_nn wn _) ((size_cut w P.E).trans (congrArg₂ (·-·) eq l))
    (len_out_of w z.left) (len_out_of w z.right) z.disj (P.net_bdd bf) pr.nonneg cap.away
  have k := z.capacity wn
  rw [eq,l] at k
  apply (add_le_add t v).trans
  exact TwoClasses.twoGroup (len w D) (len w R) b (a-b) (Scalar.I a b h n)
    (Y0 a b n) (Y1 a b n) (Z2 a b h n) n.sigma (extra a n) (dotG a n) h
    (initial a) (upper a) n.G1 (len_nn wn D) (len_nn wn R) ((len_nn wn _).trans l.le)
    k (div_nonneg pr.verified.basic.aG_nn ap.le) pr.nonneg m.outside m.inside m.both

#print axioms two_case
end
end Aloha.Window
