import PairBox
import GraphPrices
import ScalarModel

/-! The four rows of the local table, integrated in the first
coordinate. The exterior type may vary with the second coordinate. -/
namespace Aloha.Geometry
open Price Shape Pricing
noncomputable section

inductive Exterior where
  | admissible
  | special
  | other
  deriving DecidableEq

/-- R is T′ and v is the excluded part of the outside portion. -/
structure Slice (a : ℝ) where
  t : ℝ
  u : ℝ
  l : ℝ
  e : ℝ
  R : ℝ
  v : ℝ
  w' : ℝ
  ht : 0 ≤ t
  hu : 0 ≤ u
  hl : 0 ≤ l
  he : 0 ≤ e
  hv : 0 ≤ v
  rt : t ≤ R
  uw : u ≤ w'
  wa : w'+e ≤ a

namespace Slice
variable {a : ℝ} (p : Slice a) (n : Profile)

def w := p.w'+p.e
def vertex (h : 0 < p.t) : Pricing.Geometry a :=
  ⟨p.t,p.u,p.l,p.e,p.R,p.v,p.w',h,p.hu,p.hl,p.he,p.hv,p.rt,p.uw,p.wa⟩

def first (b : Bool) :=
  if b then (n.C1+n.G1)*p.u*p.w' else (n.C0+n.G0)*p.u*p.w

def fourth := 2*delta*Matrix.tauMax*p.u*p.v

def charge (b : Bool) (j : Exterior) :=
  if b then match j with
    | .admissible => n.d1
    | .special => delta-n.sigma*p.w-n.bonus
    | .other => delta-n.sigma*p.w
  else hit0 a n p.w

def third (b : Bool) (j : Exterior) :=
  if b then match j with
    | .admissible => rate (busyN p.t p.u p.l p.e p.R p.v p.w'
        (n.C1+n.G1) n.d1 Matrix.tauMax) p.t p.R
    | .special => rate (specialN p.t p.u p.l p.e p.R p.v p.w'
        (n.C1+n.G1) n.sigma n.bonus) p.t p.R
    | .other => 0
  else rate (idleN p.t p.u p.l p.e p.w (n.C0+n.G0) (hit0 a n p.w)) p.t p.R

def net (b : Bool) :=
  if b then drop p.t p.u p.l p.e (p.R+p.l+p.v)
  else drop p.t p.u p.l p.e 0 - 2*p.u*survivor p.t

theorem regular (h : 0 < p.t) (b : Bool) :
    p.third n b .admissible = bill n b (p.vertex h) := by cases b <;> rfl
theorem secondary (h : 0 < p.t) :
    p.third n true .special = billS n (p.vertex h) := rfl

theorem fourth_nn : 0 ≤ p.fourth :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dp.le)
    (tau_nonneg (by norm_num))) p.hu) p.hv

theorem zero_slice {D b z : ℝ} (q : p.t = 0) (bd : 0 ≤ b) (s : p.u ≤ z)
    (dc : delta ≤ D) : drop p.t p.u p.l p.e b ≤ D*p.u*z := by
  have one := (clip p.hu (add_nonneg p.hl p.he)).trans (rawBound p.hu (add_nonneg p.hl p.he))
  have two := fNonneg p.ht p.hl
  have three := fNonneg p.hu (add_nonneg p.he bd)
  have pay : delta*p.u^2 ≤ D*p.u*z := by
    linarith [mul_le_mul_of_nonneg_right dc (sq_nonneg p.u),
      mul_nonneg (mul_nonneg (dp.le.trans dc) p.hu) (sub_nonneg.mpr s)]
  rw [drop,q,zero_add]
  rw [q] at two
  linarith

theorem provision {z : ℝ} (p0 : p.t = 0 → z ≤ 0) : z ≤ p.t*p.R*rate z p.t p.R := by
  rcases p.ht.eq_or_lt with q|h
  · rw [← q,zero_mul,zero_mul]
    exact p0 q.symm
  have r := h.trans_le p.rt
  rw [rate,mul_div_cancel₀ _ (mul_pos h r).ne']
  exact le_max_left _ _

theorem dominates {h : ℝ} (b : Bool) (j : Exterior) (valid : Scalar.Prices a h n) :
    p.net b ≤ p.first n b + p.fourth +
      p.t*(2*p.u*p.charge n b j + p.R*p.third n b j) := by
  have h0 := valid.verified.basic
  have fw := p.fourth_nn
  have core := specialAssumptions h0 valid.special
  have bd := core.bad p.ht p.hu p.hl p.he p.hv p.rt p.uw p.wa
  cases b with
  | false =>
    let z := idleN p.t p.u p.l p.e p.w (n.C0+n.G0) (hit0 a n p.w)
    have t : p.t = 0 → z ≤ 0 := by
      intro q
      have c := p.zero_slice q le_rfl (p.uw.trans (le_add_of_nonneg_right p.he)) h0.room0
      unfold z idleN
      rw [q,mul_zero,zero_mul,sub_zero]
      rw [q] at c
      change drop 0 _ _ _ _ ≤ _*_*p.w at c
      linarith only [c,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.hu) (survivorNonneg 0)]
    have r := p.provision t
    change drop _ _ _ _ 0 - 2*p.u*survivor p.t ≤
      (n.C0+n.G0)*p.u*p.w + p.fourth + p.t*(2*p.u*hit0 a n p.w + p.R*rate z p.t p.R)
    change drop p.t p.u p.l p.e 0-2*p.u*survivor p.t -
      (n.C0+n.G0)*p.u*p.w-2*p.u*p.t*hit0 a n p.w ≤ p.t*p.R*rate z p.t p.R at r
    linarith only [fw,r]
  | true =>
    have cov := fun (q : p.t = 0) => p.zero_slice (b:=p.R+p.l+p.v) q
      (add_nonneg (add_nonneg (p.ht.trans p.rt) p.hl) p.hv) p.uw h0.room1
    cases j with
    | admissible =>
      let z := busyN p.t p.u p.l p.e p.R p.v p.w' (n.C1+n.G1) n.d1 Matrix.tauMax
      have t : p.t = 0 → z ≤ 0 := by
        intro q
        have c := cov q
        unfold z busyN
        unfold fourth at fw
        linarith only [c,fw,show 2*p.u*p.t*n.d1 = 0 by rw [q]; ring]
      have r := p.provision t
      simp only [net,first,charge,third,if_true,fourth,busyN]
      unfold z busyN at r
      linarith only [r]
    | special =>
      let z := specialN p.t p.u p.l p.e p.R p.v p.w' (n.C1+n.G1) n.sigma n.bonus
      have t : p.t = 0 → z ≤ 0 := by
        intro q
        have c := cov q
        unfold z specialN
        rw [q,mul_zero,zero_mul,sub_zero]
        rw [q] at c
        linarith only [c]
      have r := p.provision t
      simp only [net,first,charge,third,if_true,w]
      unfold specialN
      unfold z specialN at r
      linarith only [r,fw]
    | other =>
      simp only [net,first,charge,third,if_true,w]
      linarith only [bd,fw]

#print axioms dominates
end Slice
end
end Aloha.Geometry
