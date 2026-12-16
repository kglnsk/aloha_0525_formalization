import Discounts
/-! Monotonicity of the idle hit price D₀, including the branch
whose middle discount alone would not have the required monotonicity. -/
namespace Aloha.Shape
open Price
noncomputable section

structure Slope (c D v : ℝ) : Prop where
  positive : 0 ≤ c
  cover : 2*solo*rad ≤ c*(cap-rad)
  short : 2*rad*v ≤ c
  long : 2*cap*v ≤ c+2*solo*rad/cap
  endpoint : 2*cap*v ≤ D

variable {x y c d D v b : ℝ}

theorem Slope.grow (s : Slope c D v) (le : c ≤ b) : Slope b D v := by
  refine ⟨s.positive.trans le,?_,s.short.trans le,?_,s.endpoint⟩
  · exact s.cover.trans (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr rq.le))
  · linarith [s.long]

theorem Slope.pos (s : Slope c D v) : 0 < c := by
  have p := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) sp) rp
  have h := s.cover
  have := rq
  by_contra n
  linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt n) (sub_nonneg.mpr rq.le)]

theorem Slope.shortStep (s : Slope c D v) (le : x ≤ y) :
    v*(y-x) ≤ near c y-near c x := by
  have r := rp
  unfold near
  field_simp
  linarith [mul_le_mul_of_nonneg_right s.short (sub_nonneg.mpr le)]

theorem Slope.lastStep (s : Slope c D v) (le : x ≤ y) :
    v*(y-x) ≤ far D y-far D x := by
  have q := cp
  unfold far
  field_simp
  linarith [mul_le_mul_of_nonneg_right s.endpoint (sub_nonneg.mpr le)]

theorem Slope.middleStep (s : Slope c D v) (le : x ≤ y) (late : 2*solo*rad ≤ c*x) :
    v*(y-x) ≤ middle c y-middle c x := by
  have q := cp
  have h := s.long
  field_simp at h
  have aux : 2*cap^2*v ≤ c*cap + c*(x+y) - 2*solo*rad := by
    linarith [mul_le_mul_of_nonneg_left le s.positive]
  unfold middle p0 rebate
  field_simp
  linarith [mul_le_mul_of_nonneg_right aux (sub_nonneg.mpr le)]

theorem Slope.hidden (s : Slope c D v) (early : c*x ≤ 2*solo*rad) :
    near c x ≤ middle c x := by
  have r := rp
  have q := cp
  have n : near c x ≤ solo := by unfold near; field_simp; linarith
  have l : x ≤ cap-rad := (mul_le_mul_iff_right₀ s.pos).mp (early.trans s.cover)
  have f : 0 ≤ 1-rad/cap*(1+x/cap) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left l r.le,sq_nonneg (cap-rad)]
  exact sub_nonneg.mp ((hiddenId c x).symm ▸ mul_nonneg (sub_nonneg.mpr n) f)

theorem Slope.coverMiddle (s : Slope c D v) (le : x ≤ y) :
    v*(y-x)+min (near c x) (middle c x) ≤ middle c y := by
  by_cases late : 2*solo*rad ≤ c*x
  · linarith [s.middleStep le late,min_le_right (near c x) (middle c x)]
  by_cases early : c*y ≤ 2*solo*rad
  · linarith [s.shortStep le,s.hidden early,min_le_left (near c x) (middle c x)]
  let z := 2*solo*rad/c
  have t : c*z = 2*solo*rad := mul_div_cancel₀ _ s.pos.ne'
  have l : x ≤ z := (mul_le_mul_iff_right₀ s.pos).mp (by linarith)
  have u : z ≤ y := (mul_le_mul_iff_right₀ s.pos).mp (by linarith)
  linarith [s.shortStep l,s.hidden t.le,s.middleStep u t.ge,min_le_left (near c x) (middle c x)]

theorem candidateAnti (s : Slope c D v) (xx : 0 ≤ x) (le : x ≤ y) (incr : c ≤ b)
    {d' : ℝ} (slope : d'-d ≤ v*(y-x)) :
    candidate D d' b y ≤ candidate D d c x := by
  have yy := xx.trans le
  have r := rp
  have q := cp
  have n : near c y ≤ near b y := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right incr yy) (by positivity)
  have m : middle c y ≤ middle b y := by
    unfold middle
    have pos : 0 ≤ p0 y := by unfold p0; positivity
    linarith [mul_le_mul_of_nonneg_right incr pos]
  unfold candidate
  let z := min (near c x) (min (middle c x) (far D x))
  have a : z ≤ near c x := min_le_left _ _
  have f : z ≤ far D x := (min_le_right _ _).trans (min_le_right _ _)
  have g : z ≤ min (near c x) (middle c x) :=
    le_min a ((min_le_right _ _).trans (min_le_left _ _))
  have h : v*(y-x)+z ≤ min (near b y) (min (middle b y) (far D y)) := by
    apply le_min
    · linarith [s.shortStep le]
    apply le_min
    · linarith [s.coverMiddle le]
    · linarith [s.lastStep le]
  change _ ≤ d-z
  linarith

def hit (D : ℝ) (d c d' c' : ℝ → ℝ) (w : ℝ) :=
  max 0 (max (candidate D (d w) (c w) w) (candidate D (d' w) (c' w) w))

theorem hitAnti {d c d' c' : ℝ → ℝ} {a b : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y)
    (s1 : Slope (c x) D a) (s2 : Slope (c' x) D b) (lc : c x ≤ c y)
    (lc' : c' x ≤ c' y) (ld : d y-d x ≤ a*(y-x)) (ld' : d' y-d' x ≤ b*(y-x)) :
    hit D d c d' c' y ≤ hit D d c d' c' x :=
  max_le_max le_rfl (max_le_max (candidateAnti s1 x0 xy lc ld) (candidateAnti s2 x0 xy lc' ld'))

#print axioms hitAnti
end
end Aloha.Shape
