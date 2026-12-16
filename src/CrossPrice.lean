import CrossKernel

/-! The two price coefficients and the two position shares are
estimated separately. The factor 1/4 is for ordered original pairs. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

abbrev dataBridge (A : Frame P K t) (q r : A.Player) :=
  A.tape.bridge t (A.leftover q r) (A.owner q) (A.owner r)

theorem bridge_swap (q r : A.Player) : A.dataBridge r q = (A.dataBridge q r).flip := by
  rw [dataBridge,leftover_swap r q]
  rfl

theorem length_at (v : A.Valid) : len A.w A.B = A.a := (A.tape.length_eq t v.1 A.w).symm

theorem price_from_basic (v : A.Valid) (q : A.Player) : A.coefficient q ≤
    if A.tag then A.n.G1 else A.n.G0-Scalar.dotG A.a A.n*(A.geo q).w := by
  rw [coefficient]
  split
  · next s =>
      obtain ⟨y,_,p,_⟩ := player_pair v s q
      rw [tag,p.arity]
      exact v.2.2.2.verified.basic.Gs_le
  simp only [baseG,prices,Scalar.dotG,Pricing.Geometry.coord]
  split
  · exact le_rfl
  exact le_of_eq (by ring)

namespace apart
variable (e : A.apart q r) (v : A.Valid)
include e v

theorem chi_price : (A.coefficient q + A.coefficient r)/8 ≤
    (A.dataBridge q r).chi A.w A.a A.n / 2 := by
  have g : (A.dataBridge q r).busy = A.tag := by
    change decide (Poisson.count A.B (A.leftover q r) = 1) = _
    rw [e.leftover_count v]
    rfl
  have h := price_from_basic v q
  have f := price_from_basic v r
  rw [Bridge.chi,g]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 2))
  by_cases b : A.tag
  · rw [if_pos b] at f h ⊢
    linarith
  rw [if_neg b] at f h ⊢
  have n : 0 ≤ Scalar.dotG A.a A.n :=
    div_nonneg v.2.2.2.verified.basic.aG_nn v.2.2.1.le
  have u : len A.w (A.dataBridge q r).U ≤ (A.geo q).w := (e.inside_lengths v).2
  have a : len A.w (A.dataBridge q r).V ≤ (A.geo r).w := by
    have := (e.flip.inside_lengths v).2
    rw [inner,leftover_swap r q] at this
    exact this
  linarith only [f,h,mul_le_mul_of_nonneg_left (add_le_add u a) n]

theorem cost_bound (s : lives A.w A.z) :
    A.interaction q r / 4 ≤ (A.dataBridge q r).coefficient A.w A.a A.n := by
  have x := e.share_le v s
  have y := e.flip.share_le v s
  rw [inner,outer,leftover_swap r q] at y
  let c := A.dataBridge q r
  have h : 0 ≤ c.chi A.w A.a A.n / 2 := div_nonneg (Bridge.chi_nn _ _ _ _) (by norm_num)
  rw [interaction,show (A.coefficient q + A.coefficient r)/2 * (A.geo q).s * (A.geo r).s / 4 =
      (A.coefficient q + A.coefficient r)/8 * (A.geo q).s * (A.geo r).s by ring]
  exact mul_le_mul
    (mul_le_mul (e.chi_price v) x (A.geo q).sn h) y (A.geo r).sn
    (mul_nonneg h (div_nonneg (len_nn A.wn _) (len_nn A.wn _)))

theorem marked : A.tape.markPair t (A.point q) (A.point r) (A.leftover q r) := by
  have l := q.property.1.live v
  have m := r.property.1.live v
  have g : A.point q ::ₘ A.point r ::ₘ A.leftover q r = A.z := others_eq _ (e.separate v).1
  rw [Tape.markPair,g]
  exact ⟨⟨_,l.lt,l.start.1.left,(Tape.count_history _ _ _).trans l.start.1.arity⟩,
    ⟨_,m.lt,m.start.1.left,(Tape.count_history _ _ _).trans m.start.1.arity⟩⟩

theorem charge (s : lives A.w A.z) :
    A.interaction q r / 4 ≤
      A.tape.crossSource t A.w A.n (A.point q) (A.point r) (A.leftover q r) := by
  rw [Tape.crossSource,if_pos (e.marked v),Tape.source_eq (e.ready v) (e.groups_eq v),
    length_at v]
  have h := e.flip.point_outside v
  rw [leftover_swap r q] at h
  exact (e.cost_bound v s).trans (Bridge.rect_lower
    (Bridge.coeff_nn _ _ _ _ A.wn) (e.point_outside v) h)

#print axioms charge
end apart
end
end Aloha.Frame
