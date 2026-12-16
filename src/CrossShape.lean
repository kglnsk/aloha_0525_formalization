import CrossLength

/-! A pair of inside sets U,V and their outside restoring supports X,Y.
Each of the two orderings receives half the price. With a one-point
background the intersection term becomes a one-point insertion. -/
namespace Aloha
open Geometry Finset Price Pricing
open scoped Classical
noncomputable section

structure Bridge (K : Type) where
  U : Finset K
  V : Finset K
  X : Finset K
  Y : Finset K
  busy : Bool

namespace Bridge
variable {K : Type}

instance [Fintype K] : Fintype (Bridge K) :=
  Fintype.ofInjective (fun G => (G.U,G.V,G.X,G.Y,G.busy))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp at h; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; rfl)

variable (C : Bridge K) (w : K → ℝ) (a : ℝ) (n : Profile)

def flip : Bridge K := ⟨C.V,C.U,C.Y,C.X,C.busy⟩

def chi := max (if C.busy then n.G1/2 else
  (n.G0-Scalar.dotG a n*((len w C.U+len w C.V)/2))/2) 0

def coefficient := C.chi w a n / 2 * (len w C.U / len w C.X) * (len w C.V / len w C.Y)

def rect (S T : Finset K) (c : ℝ) (k l : K) :=
  onRect S T (fun _ _ => c) k l + onRect T S (fun _ _ => c) k l

def source := rect C.X C.Y (C.coefficient w a n)

def left := if C.busy then C.U \ C.V else C.U
def right := if C.busy then C.V \ C.U else C.V

def target := rect C.left C.right (C.chi w a n / 2)

def single (k : K) := if C.busy ∧ k ∈ C.U ∩ C.V then C.chi w a n * a else 0

theorem flip_chi : C.flip.chi w a n = C.chi w a n := by
  simp only [chi,flip,add_comm (len w C.V) (len w C.U)]

theorem flip_coeff : C.flip.coefficient w a n = C.coefficient w a n := by
  rw [coefficient,flip_chi,coefficient]
  simp only [flip]
  ring

theorem flip_source : C.flip.source w a n = C.source w a n := by
  rw [source,flip_coeff,source]
  funext k l
  exact add_comm _ _

theorem flip_target : C.flip.target w a n = C.target w a n := by
  rw [target,flip_chi,target]
  funext k l
  exact add_comm _ _

theorem flip_single : C.flip.single w a n = C.single w a n := by
  funext k
  rw [single,flip_chi,single]
  simp only [flip,inter_comm C.V C.U]

theorem chi_nn : 0 ≤ C.chi w a n := le_max_right _ _

theorem coeff_nn (wn : 0 ≤ w) : 0 ≤ C.coefficient w a n :=
  mul_nonneg (mul_nonneg (div_nonneg (C.chi_nn _ _ _) (by norm_num))
    (div_nonneg (len_nn wn _) (len_nn wn _))) (div_nonneg (len_nn wn _) (len_nn wn _))

theorem rect_nn (S T : Finset K) {c : ℝ} (p : 0 ≤ c) (k l : K) : 0 ≤ rect S T c k l := by
  unfold rect onRect
  split_ifs <;> simp [p]

theorem source_nn (wn : 0 ≤ w) (k l : K) : 0 ≤ C.source w a n k l :=
  rect_nn _ _ (C.coeff_nn w a n wn) _ _

theorem target_nn (k l : K) : 0 ≤ C.target w a n k l :=
  rect_nn _ _ (div_nonneg (C.chi_nn _ _ _) (by norm_num)) _ _

theorem single_nn (h : 0 ≤ a) (k : K) : 0 ≤ C.single w a n k := by
  unfold single
  split
  · exact mul_nonneg (C.chi_nn _ _ _) h
  exact le_rfl

theorem rect_lower {S T : Finset K} {c : ℝ} (p : 0 ≤ c) {k l : K} (x : k ∈ S) (y : l ∈ T) :
    c ≤ rect S T c k l := by
  simp only [rect,onRect,if_pos (And.intro x y)]
  exact le_add_of_nonneg_right (by split <;> first | exact p | exact le_rfl)

#print axioms flip_source
end Bridge
end
end Aloha
