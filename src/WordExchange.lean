import LabelLaw

/-! Change of variables on the event that the public prefix was visited.
The transferred cost can be compared at each fixed population size. -/
namespace Aloha
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {P K J I : Type} [Fintype K] [Fintype P] {t : ℕ} {W : Reference.Word K J I}
  {D : Tape K} {A : Frame P K t} {w : K → ℝ}

namespace Frame
def sent (A : Frame P K t) := if A.Valid then A.charges else 0
def received (A : Frame P K t) := ∑ d, A.inflow d

theorem sent_eq (A : Frame P K t) :
    A.sent = ∑ d, ∑ u, A.w u * A.yielded d u := by
  by_cases a : A.Valid
  · simp only [sent,yielded,if_pos a,outgoing a]
  simp [sent,yielded,a]

theorem back_on_word (p : A.tape.Represents t W) (endq : A.tape.Ends t) (d : P) (u : K) :
    (if W.TrueWord (A.replace d u).z then (A.replace d u).yielded d (A.loc d) else 0) ≤
    if W.TrueWord A.z then (A.replace d u).yielded d (A.loc d) else 0 := by
  by_cases j : W.TrueWord (A.replace d u).z
  · rw [if_pos j]
    by_cases h : u ∈ A.candidates d
    · obtain ⟨a,g,f⟩ := mem_candidates.mp h
      have z := Arrow.same_public (A:=A.replace d u) p a endq f j
      rw [replace_back] at z
      rw [if_pos z]
    rw [no_inverse h]
    simp
  rw [if_neg j]
  split
  · exact yielded_nn _ _ _
  exact le_rfl

theorem back_sum (p : A.tape.Represents t W) (endq : A.tape.Ends t) (d : P) :
    (∑ u, A.w u * (if W.TrueWord (A.replace d u).z then
      (A.replace d u).yielded d (A.loc d) else 0)) ≤
      if W.TrueWord A.z then A.inflow d else 0 := by
  refine le_trans (sum_le_sum (s:=univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (back_on_word p endq d u) (A.wn u))) ?_
  by_cases e : W.TrueWord A.z <;> simp [e,inflow]
end Frame

namespace Tape

def frame (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (n : Profile) (loc : P → K) : Frame P K t :=
  ⟨D,loc,w,wn,n⟩

theorem one_label (p : D.Represents t W) (endq : D.Ends t) (wn : 0 ≤ w) (n : Profile)
    (d : P) :
    (∑ loc : P → K, iid w loc * ∑ u, w u * (if W.TrueWord (cloud univ loc) then
      (D.frame t wn n loc).yielded d u else 0)) ≤
    ∑ loc : P → K, iid w loc * (if W.TrueWord (cloud univ loc) then
      (D.frame t wn n loc).inflow d else 0) := by
  rw [switch_sum w d (fun loc u => if W.TrueWord (cloud univ loc) then
    (D.frame t wn n loc).yielded d u else 0)]
  exact sum_le_sum fun loc _ => mul_le_mul_of_nonneg_left
    (Frame.back_sum (A:=D.frame t wn n loc) p endq d) (iid_nn wn loc)

theorem exchange (P : Type) [Fintype P] (p : D.Represents t W) (endq : D.Ends t)
    (wn : 0 ≤ w) (n : Profile) :
    (∑ loc : P → K, iid w loc * (if W.TrueWord (cloud univ loc) then
      (D.frame t wn n loc).sent else 0)) ≤
    ∑ loc : P → K, iid w loc * (if W.TrueWord (cloud univ loc) then
      (D.frame t wn n loc).received else 0) := by
  have h := sum_le_sum (s:=univ) (fun d (_ : d ∈ (univ : Finset P)) =>
    one_label p endq wn n d)
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun d (loc : P → K) =>
    iid w loc * (if W.TrueWord (cloud univ loc) then (D.frame t wn n loc).inflow d else 0))] at h
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_)) <;>
    apply sum_congr rfl <;> intro loc _ <;>
    by_cases k : W.TrueWord (cloud univ loc) <;>
    simp [k,Frame.sent_eq,Frame.received,← mul_sum,frame]

#print axioms exchange
end Tape
end
end Aloha
