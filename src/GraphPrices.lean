import VertexPrices
import Quadratic

/-! Graph inequality with all matrix hypotheses discharged for the
checked witness, using the geometry of each participating vertex. -/
namespace Aloha.Pricing
open Price Matrix Shape Graph
noncomputable section

variable {a : ℝ} {n : Profile}
variable {V W O : Type} [Fintype V] [Fintype W] {F : W → Finset V}

def branch (n : Profile) (b : Bool) := if b then n.g1 else n.g0
def baseG (n : Profile) (b : Bool) (x : Geometry a) := (prices n b x.coord).Gbase

theorem graphPrice (ap : 0 < a) (h : Certified n) (b : Bool)
    (size : Sizes F) (org : V → O) (r : V → Bool) (x : V → Geometry a)
    (bound : ∀ i, ((cluster org i).card:ℝ) ≤ j (r i)) (pos : ∀ i, 0 < bill n b (x i)) :
    (∑ i, bill n b (x i)/2) - directed F (fun i => fee (r i) (x i)) ≤
      branch n b + cross F org (fun i k =>
        (baseG n b (x i)+baseG n b (x k))/2*(x i).s*(x k).s) / 4 := by
  let p := fun i => prices n b (x i).coord
  have C := fun i => h.matrices b (r i) ((x i).cn ap) ((x i).cu ap) (degreeGrid size i)
  have nn : 0 ≤ branch n b := by cases b; exact h.basic.g0_nn; exact h.basic.g1_nn
  exact quadratic size org (fun i => j (r i)) (fun i => (x i).s)
    (fun i => P b (r i) (degree F i) (p i)) (fun i => diag b (r i) (degree F i) (p i))
    (fun i => baseG n b (x i)) (fun i => bill n b (x i)) (fun i => fee (r i) (x i))
    (branch n b) nn (fun i => (x i).sn) (fun _ => le_max_right _ _)
    (fun i => (C i).A) (fun i => (C i).G) bound (fun i => (C i).degree)
    (fun i => (C i).cross) (fun i => vertexStep ap h.basic b (r i) (x i) (pos i) (degreeGrid size i))

theorem j2 (r : Bool) : j r ≤ 2 := by cases r <;> norm_num [j,Numeric.kind]

theorem specialAssumptions (h : Basic n) (s : n.bonus + (cap+a)*n.sigma ≤ zeta) :
    Special a (n.C1+n.G1) n.sigma n.bonus n.Gs :=
  ⟨by linarith [h.roomSec],s,h.sigma_nn,h.bonus_nn,h.Gs_nn,h.room1⟩

theorem separate (h : Basic n) (s : n.bonus+(cap+a)*n.sigma ≤ zeta)
    (x : Geometry a) (pos : 0 < billS n x) :
    billS n x ≤ 2*n.bonus*x.s-n.Gs*x.s^2 ∧ billS n x ≤ gamma := by
  have le := (specialAssumptions h s).vertex x.ht x.hu x.hl x.he x.hv x.rt x.uw x.wa pos
  exact ⟨le,(specialCap h.Gs_nn h.gs_nn h.secondary le).trans h.gs_le⟩

theorem specialGraph (h : Basic n) (s : n.bonus+(cap+a)*n.sigma ≤ zeta)
    (size : Sizes F) (org : V → O) (r : V → Bool) (x : V → Geometry a)
    (bound : ∀ i, ((cluster org i).card:ℝ) ≤ j (r i)) (pos : ∀ i, 0 < billS n (x i)) :
    (∑ i, billS n (x i)/2) - directed F (fun i => fee (r i) (x i)) ≤
      n.gs + cross F org (fun i k => n.Gs*(x i).s*(x k).s) / 4 := by
  let E := fun i => degree F i*f (r i)*J
  have pay : ∀ i, degree F i*n.bonus/4 ≤ E i := by
    intro i
    have d := grid0 (degreeGrid size i)
    have f_le := mul_le_mul_of_nonneg_right (phi_f (r i)) Jpos.le
    have u : n.bonus/4 ≤ f (r i)*J := by linarith [h.bonus_le]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left u d]
  have C := fun i => specialMatrix (grid0 (degreeGrid size i)) (j2 (r i))
    h.bonus_nn (pay i) h.secondary
  have loc : ∀ i, billS n (x i)-2*degree F i*fee (r i) (x i) ≤
      2*max (n.bonus-E i) 0*(x i).s-n.Gs*(x i).s^2 := by
    intro i
    rw [show 2*degree F i*fee (r i) (x i) = 2*E i*(x i).s by unfold fee E; ring]
    exact subtractDegree (x i).sn (separate h s (x i) (pos i)).1
  have q := quadratic size org (fun i => j (r i)) (fun i => (x i).s)
    (fun i => max (n.bonus-E i) 0) (fun _ => n.Gs) (fun _ => n.Gs)
    (fun i => billS n (x i)) (fun i => fee (r i) (x i)) n.gs h.gs_nn
    (fun i => (x i).sn) (fun _ => le_max_right _ _) (fun _ => h.Gs_nn)
    (fun _ => h.Gs_nn) bound (fun i => (C i).1) (fun i => (C i).2) loc
  simpa only [show (n.Gs+n.Gs)/2 = n.Gs by ring] using q

#print axioms graphPrice
#print axioms specialGraph
end
end Aloha.Pricing
