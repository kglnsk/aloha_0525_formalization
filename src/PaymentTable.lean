import BillColumn

/-! Discrete integration of all four rows. In the zero-background case
the first rectangle extends to the broad set. Nothing in this proof
requires the exterior classes to have positive mass. -/
namespace Aloha.Geometry
open Price Shape Pricing Finset
open scoped Classical
noncomputable section

variable {K : Type}

structure Band (D : Box K) (B : Finset K) where
  T : Finset K
  small : D.S \ B ⊆ T
  large : T ⊆ D.R \ B
  kind : K → Exterior

namespace Band
variable {D : Box K} {B : Finset K} (H : Band D B) {w : K → ℝ} (wn : 0 ≤ w)

def excluded := (D.R \ B) \ H.T
def entrance (D : Box K) (B : Finset K) (b : Bool) :=
  if b then D.R ∩ B else (D.R ∩ B) ∪ (D.E ∩ B)

theorem entrance_len (D : Box K) (B : Finset K) (w : K → ℝ) (b : Bool) :
    len w (entrance D B b) = if b then D.width w B else D.width w B+D.e w B := by
  cases b
  · exact sum_union (D.disj.symm.mono inter_subset_left inter_subset_left)
  rfl

theorem wide (D : Box K) (B : Finset K) (wn : 0 ≤ w) :
    D.width w B + D.e w B ≤ len w B := by
  rw [← show len w (entrance D B false) = D.width w B+D.e w B from entrance_len _ _ _ false]
  exact len_le wn (union_subset inter_subset_right inter_subset_right)

def data : Slice (len w B) where
  t := D.t w B
  u := D.u w B
  l := D.l w B
  e := D.e w B
  R := len w H.T
  v := len w H.excluded
  w' := D.width w B
  ht := len_nn wn _
  hu := len_nn wn _
  hl := len_nn wn _
  he := len_nn wn _
  hv := len_nn wn _
  rt := len_le wn H.small
  uw := len_le wn (inter_subset_inter_right D.sub)
  wa := wide D B wn

theorem agrees (b : Bool) : (H.data wn).net b = D.adjusted w B b := by
  have g : len w H.excluded = D.left w B - len w H.T := len_diff w H.large
  cases b
  · rfl
  change drop (D.t w B) (D.u w B) (D.l w B) (D.e w B)
    (len w H.T + D.l w B + len w H.excluded) = _
  rw [g,show len w H.T+D.l w B+(D.left w B-len w H.T) = D.l w B+D.left w B by ring]
  simp [Box.adjusted]

variable (n : Profile)

def row1 (D : Box K) (B : Finset K) (b : Bool) :=
  onRect (entrance D B b) (D.S ∩ B)
    (fun _ _ => (if b then n.C1+n.G1 else n.C0+n.G0)/2)

def row2 (b : Bool) := onRect (D.S ∩ B) (D.S \ B) (fun _ z =>
  (H.data wn).charge n b (H.kind z))

def row3 (b : Bool) := onRect H.T (D.S \ B) (fun _ z =>
  (H.data wn).third n b (H.kind z) / 2)

def row4 := onRect H.excluded (D.S ∩ B) (fun _ _ => delta*Matrix.tauMax)

def payment (b : Bool) (x z : K) :=
  row1 n D B b x z + H.row4 x z + (H.row2 wn n b x z + H.row3 wn n b x z)

variable [Fintype K]

theorem fixed_rows (b : Bool) : area w univ univ (row1 n D B b) + area w univ univ H.row4 =
    ((H.data wn).first n b+(H.data wn).fourth)/2 := by
  rw [row1,row4,area_rectangle _ (subset_univ _) (subset_univ _),
    area_rectangle _ (subset_univ _) (subset_univ _),entrance_len]
  cases b <;> simp only [Slice.first,Slice.w,Slice.fourth,data,Box.u,if_true,Bool.false_eq_true,
    if_false] <;> ring

theorem column (S T : Finset K) (g : K → ℝ) :
    area w univ univ (onRect S T (fun _ z => g z)) = ∑ z ∈ T, w z*(len w S*g z) := by
  rw [area_inter,univ_inter,univ_inter,area]
  simp_rw [← sum_mul,len,mul_left_comm _ (∑ k ∈ S, w k),← mul_sum]

theorem middle_rows (b : Bool) :
    area w univ univ (H.row2 wn n b) + area w univ univ (H.row3 wn n b) =
    ∑ z ∈ D.S \ B, w z*(2*(H.data wn).u*(H.data wn).charge n b (H.kind z)+
      (H.data wn).R*(H.data wn).third n b (H.kind z))/2 := by
  rw [row2,row3,column,column,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by
    change w z * ((H.data wn).u*_) + w z*((H.data wn).R*_) = _
    ring

/-- All four payments integrated on the complete position space,
including the extension off the active rectangle. -/
theorem cover {h : ℝ} (valid : Scalar.Prices (len w B) h n) (b : Bool) :
    area w D.R D.S (D.stepCost w B b) ≤ area w univ univ (H.payment wn n b) := by
  let p := H.data wn
  have bound (z : K) :
      p.net b - p.first n b-p.fourth ≤ p.t*(2*p.u*p.charge n b (H.kind z)+
        p.R*p.third n b (H.kind z)) := by
    linarith only [p.dominates n b (H.kind z) valid]
  have dom : p.net b - p.first n b-p.fourth ≤
      ∑ z ∈ D.S \ B, w z*(2*p.u*p.charge n b (H.kind z)+p.R*p.third n b (H.kind z)) := by
    rcases p.ht.eq_or_lt with q|u
    · have h0 := p.dominates n b .other valid
      rw [← q,zero_mul,add_zero] at h0
      have q0 : ∑ z ∈ D.S \ B, w z = 0 := q.symm
      rw [sum_eq_zero (fun k a => by rw [(sum_eq_zero_iff_of_nonneg
        (fun k _ => wn k)).mp q0 k a,zero_mul])]
      linarith
    have low (z : K) := (div_le_iff₀ u).mpr
      (by rw [mul_comm _ p.t]; exact bound z :
        p.net b - p.first n b-p.fourth ≤ (2*p.u*p.charge n b (H.kind z)+p.R*p.third n b (H.kind z))*p.t)
    have q := sum_le_sum (s:=D.S \ B) fun z _ => mul_le_mul_of_nonneg_left (low z) (wn z)
    rw [← sum_mul,show ∑ z ∈ D.S \ B, w z = p.t from rfl,mul_div_cancel₀ _ u.ne'] at q
    exact q
  rw [D.integration w B wn b,← H.agrees wn]
  change _ ≤ area w univ univ (fun x z => row1 n D B b x z+H.row4 x z+
    (H.row2 wn n b x z+H.row3 wn n b x z))
  rw [area_add,area_add,area_add,H.fixed_rows wn n,H.middle_rows wn n,← sum_div]
  unfold p at dom
  linarith only [dom]

#print axioms cover
end Band
end
end Aloha.Geometry
