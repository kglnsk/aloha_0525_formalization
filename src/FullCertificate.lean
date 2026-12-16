import Selection

/-! All numerical assumptions of the scalar tests, simultaneously,
with a measurable choice and explicit uniform bounds on log weights. -/

namespace Aloha.Certificate
open Pricing Price Aloha.Matrix
noncomputable section

def logsInRange (n : Numeric.Node) : Bool :=
  decide (-5 ≤ n.ell0 ∧ n.ell0 ≤ 13 ∧ -5 ≤ n.ell1 ∧ n.ell1 ≤ 13)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem logTable : Numeric.nodes.all logsInRange = true := by decide +kernel

def BoundedLogs (n : Profile) : Prop :=
  (-5 ≤ n.ell0 ∧ n.ell0 ≤ 13) ∧ (-5 ≤ n.ell1 ∧ n.ell1 ≤ 13)

theorem log_node {n : Numeric.Node} (h : n ∈ Numeric.nodes) : BoundedLogs (profile n) := by
  obtain ⟨l,r,s,t⟩ := of_decide_eq_true (List.all_eq_true.mp logTable n h :
    decide (-5 ≤ n.ell0 ∧ n.ell0 ≤ 13 ∧ -5 ≤ n.ell1 ∧ n.ell1 ≤ 13) = true)
  exact ⟨⟨by simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr l,
    by simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr r⟩,
    by simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr s,
    by simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr t⟩

theorem log_mix {x y t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (a : -5 ≤ x ∧ x ≤ 13)
    (b : -5 ≤ y ∧ y ≤ 13) : -5 ≤ lerp t x y ∧ lerp t x y ≤ 13 := by
  have k (r : ℝ) : lerp t r r = r := by unfold lerp; ring
  exact ⟨(k _).symm.trans_le (lerp_mono t0 t1 a.1 b.1),
    (lerp_mono t0 t1 a.2 b.2).trans_eq (k _)⟩

theorem logs (a : ℝ) : BoundedLogs (witness a) := by
  by_cases e : a < 1/20000
  · rw [witness,if_pos e]
    norm_num [BoundedLogs]
  rcases (valid a (by linarith)).1 with h|h|⟨x,y,t,p,q,r,f,_⟩
  · exact False.elim (e h.1)
  · have e' : witness a = Tail.bigRow := h.2
    rw [e']
    norm_num [BoundedLogs]
  obtain ⟨l,u⟩ := Numeric.memPair p
  obtain ⟨l0,l1⟩ := log_node l
  obtain ⟨u0,u1⟩ := log_node u
  rw [f]
  exact ⟨log_mix q r l0 u0,log_mix q r l1 u1⟩

structure MeasurableRows (n : ℝ → Profile) : Prop where
  a : Measurable (fun x => (n x).a)
  ell0 : Measurable (fun x => (n x).ell0)
  ell1 : Measurable (fun x => (n x).ell1)
  g0 : Measurable (fun x => (n x).g0)
  g1 : Measurable (fun x => (n x).g1)
  G0 : Measurable (fun x => (n x).G0)
  G1 : Measurable (fun x => (n x).G1)
  d0 : Measurable (fun x => (n x).d0)
  d1 : Measurable (fun x => (n x).d1)
  C0 : Measurable (fun x => (n x).C0)
  C1 : Measurable (fun x => (n x).C1)
  ds : Measurable (fun x => (n x).ds)
  sigma : Measurable (fun x => (n x).sigma)
  ad : Measurable (fun x => (n x).ad)
  aG : Measurable (fun x => (n x).aG)
  ac : Measurable (fun x => (n x).ac)
  c : Measurable (fun x => (n x).c)
  ads : Measurable (fun x => (n x).ads)
  bonus : Measurable (fun x => (n x).bonus)
  mix : Measurable (fun x => (n x).mix)
  Gs : Measurable (fun x => (n x).Gs)
  gs : Measurable (fun x => (n x).gs)

theorem measurable : MeasurableRows witness := by
  constructor <;> exact measurable_entry (fun _ _ _ => rfl)

theorem nullRow : (witness 0).ell0 = 0 ∧ (witness 0).ell1 = 0 ∧
    Normal.Z 0 (witness 0).ell0 (witness 0).ell1 (Normal.clock 0) = 1 := by
  rw [witness,if_pos (by norm_num : (0:ℝ) < 1/20000), Tail.smallRow_ell0,Tail.smallRow_ell1]
  exact ⟨rfl,rfl,Tail.noClockZ (by norm_num [Normal.clock])⟩

def Fixed : Prop :=
  M = 21/40 ∧ 0 < alpha ∧ 0 < omegaP ∧ 1 < lam ∧ 0 < eps ∧ eps < delta ∧
  0 < xi ∧ 1/2 ≤ phi ∧ phi ≤ 1 ∧ 0 < rad ∧ rad < cap ∧ 0 < solo ∧
  0 < beta ∧ 0 < gamma ∧ 0 < mu ∧ 0 < y0 ∧ y0 < L ∧ L < L2 ∧
    (6+4*phi)*J ≤ beta ∧ beta ≤ rho ∧ rho ≤ delta ∧ rho+J ≤ beta+mu ∧
    beta+mu+nu ≤ 2*delta ∧ (4+4*phi)*J+gamma ≤ beta ∧
    (4+6*phi)*J+gamma ≤ beta ∧ gamma ≤ 2*J ∧
    W ≤ delta-2*J ∧ W ≤ 2*win ∧ 0 < psi ∧ psi ≤ eta ∧
    lamR+J*L2-win ≤ mu*y0 ∧ solo ≤ beta*rad ∧ solo ≤ delta-(4+2*phi)*J ∧
    73*M ≤ 1080*beta' ∧ cfree ≤ beta

theorem fixed : Fixed := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,betaPos,gammapos,mupos,?_,?_,?_,fixedPrices⟩
  all_goals norm_num [alpha,omegaP,lam,eps,delta,xi,phi,rad,cap,solo,y0,L,L2]

theorem slopes : Measurable (fun a => (witness a).ad/a) ∧
    Measurable (fun a => (witness a).ads/a) ∧ Measurable (fun a => (witness a).ac/a) ∧
    Measurable (fun a => Scalar.dotG a (witness a)) :=
  ⟨measurable.ad.div measurable_id, measurable.ads.div measurable_id,
    measurable.ac.div measurable_id,measurable.aG.div measurable_id⟩

structure Complete (n : ℝ → Profile) : Prop where
  constants : Fixed
  measurableRows : MeasurableRows n
  bounded : ∀ a, BoundedLogs (n a)
  zero : (n 0).ell0 = 0 ∧ (n 0).ell1 = 0 ∧
    Normal.Z 0 (n 0).ell0 (n 0).ell1 (Normal.clock 0) = 1
  chosen : ∀ a, 0 < a → Selected a (n a)
  tests : ∀ a, 0 < a → Scalar.Tests a (n a)
  matrices : ∀ (a : ℝ), 0 < a → ∀ (b r : Bool) (w m : ℝ), 0 ≤ w → w ≤ a → Graph.Grid m →
    Matrices b r m (prices (n a) b (w/a))

theorem full : Complete witness := by
  refine ⟨fixed, measurable, logs, nullRow,fun a p => (valid a p).1,fun a p => (valid a p).2,?_⟩
  intro a p b r w m l u g
  exact (valid a p).2.prices.verified.matrices b r
    (div_nonneg l p.le) ((div_le_one p).mpr u) g

/-- All lengths, both tails and all knots. The theorem needs no oracle
for a discrete check, analytic bound, interpolation or volume parameter. -/
theorem numerical : M = 21/40 ∧ ∃ n, Complete n := ⟨rfl, witness, full⟩

#print axioms full
#print axioms numerical
end
end Aloha.Certificate
