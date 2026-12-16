import ResidualMix

/-! Amplification by padding and reusing residual packets. Each
generation of b bins has mean input b A. Its output can therefore
be padded up to that same mean before the next generation. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

namespace Script
variable [Fintype K] [Fintype L] {w : K → ℝ} {q : L → ℝ}

theorem gain_stage (s : Script K) (t : Script L)
    (wn : 0 ≤ w) (qn : 0 ≤ q) (qt : size q = 1) :
    avg (marked w q) (s.stage t).gain =
      avg w s.gain + avg w (fun x => draw q (s.rest x).card t.gain) := by
  have g (a : Script K) (z : Multiset (K × L)) :
      (a.read Prod.fst).gain z = a.gain (z.map Prod.fst) := by
    simp [gain,delivered_read,time_read]
  have h (z : Multiset (K × L)) : (t.read Prod.snd).gain z = t.gain (z.map Prod.snd) := by
    simp [gain,delivered_read,time_read]
  simp only [stage,funext (gain_seq _ _)]
  rw [avg_add (marked_nn wn qn) (gain_bdd _) ((gain_bdd _).comp _)]
  simp only [funext (g s),avg_fst w qt,h]
  rw [avg_retained w qt]

end Script

namespace Block
variable {B P : Block}

theorem positive_mass (p : 0 < P.gain) : 0 < P.mass := by
  have h := P.residual_nn
  unfold residual at h
  linarith only [h,p,P.gain_eq,P.duration_nn]

/-- At fixed input mass per bin the total error is sublinear. We
only need to make it smaller than half the proposed advantage. -/
theorem error_budget (B : Block) {G : ℝ} (g : 0 < G) (D : ℝ) :
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ 0 < n ∧
      3 * (D^2 / c) + c * ((B.replicate n).mass + (B.replicate n).fluctuation +
        (B.replicate n).residual) ≤ n * (G/2) := by
  let V := B.mass + B.fluctuation + B.residual
  have v : 0 ≤ V := add_nonneg (add_nonneg B.mass_nn B.fluctuation_nn) B.residual_nn
  let c := (G/4) / (V+1)
  have cp : 0 < c := by unfold c; positivity
  have q : c*(V+1) = G/4 := div_mul_cancel₀ _ (by positivity)
  have t : c*V ≤ G/4 := by linarith only [q,cp]
  obtain ⟨n,h⟩ := exists_nat_gt (3 * (D^2/c) / (G/4))
  have np : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) h)
  refine ⟨c,n,cp,np,?_⟩
  rw [replicate_mass,replicate_fluctuation,replicate_residual,← mul_add,← mul_add]
  have j := (div_lt_iff₀ (by positivity : 0 < G/4)).mp h
  change 3 * (D^2 / c) + c * (n * V) ≤ _
  linarith only [j,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n)]

/-- Reuse a residual of mean bA on b virtual copies of P. The
initial input law of the whole new experiment is still Poisson. -/
theorem next_stage (p : 0 < P.gain) {b : ℕ} (bp : 0 < b)
    (r : B.residual = b * P.mass) {D c : ℝ} (dn : 0 ≤ D)
    (h : ∀ x, |P.play.gain x| ≤ D) (cp : 0 < c)
    (err : 3 * (D^2 / c) + c * (B.mass + B.fluctuation + B.residual) ≤
      b * (P.gain/2)) :
    ∃ C : Block, C.residual ≤ b * P.mass ∧ B.gain + b * (P.gain/2) ≤ C.gain := by
  have e : size (copies (Fin b) P.w) = B.residual := by
    rw [copies_mass,Fintype.card_fin,r]; rfl
  have a : 0 < size (copies (Fin b) P.w) := by
    have := positive_mass p
    rw [e,r]; positivity
  obtain ⟨q,qn,qt,qw⟩ := normalized a (copies_nn (Fin b) P.wn)
  let t := P.play.allBins (Fin b)
  let C : Block := ⟨B.Key × (Fin b × P.Key),inferInstance,marked B.w q,
    marked_nn B.wn qn,B.play.stage t⟩
  have g : C.gain = B.gain +
      avg B.w (fun x => draw q (B.play.rest x).card (together (Fin b) P.play.gain)) := by
    have u := B.play.gain_stage t B.wn qn qt
    unfold t at u
    rw [Script.gain_bins] at u
    exact u
  have m : C.mass = B.mass := marked_mass B.w qt
  have d : B.successes ≤ C.successes := by
    have u := B.play.delivered_stage t B.wn qn qt
    change B.successes ≤ avg (marked B.w q) (B.play.stage t).delivered
    rw [u]
    apply le_add_of_nonneg_right
    apply avg_nn B.wn
    intro x
    have v := draw_mono (a := fun _ => 0) (n := (B.play.rest x).card)
      qn (fun y _ => t.wins_nn y)
    rw [draw_const qt] at v
    exact v
  refine ⟨C,?_,?_⟩
  · rw [← r,residual,residual,m]
    exact sub_le_sub_left d _
  have j := B.reroute P.wn e qn qt qw dn cp h
  rw [Fintype.card_fin] at j
  change (b:ℝ) * P.gain ≤ _ at j
  linarith only [g,err,j]

theorem advance (p : 0 < P.gain) {m : ℕ} (mp : 0 < m)
    (r : B.residual ≤ m * P.mass) :
    ∃ (n : ℕ) (C : Block), 0 < n ∧ C.residual ≤ (n*m : ℕ) * P.mass ∧
      n * B.gain + (n*m : ℕ) * (P.gain/2) ≤ C.gain := by
  obtain ⟨E,eg,er⟩ := B.pad r
  obtain ⟨D,dn,h⟩ := P.play.gain_bdd
  obtain ⟨c,n,cp,np,err⟩ := error_budget E p D
  have r' : (E.replicate n).residual = (n*m : ℕ) * P.mass := by
    rw [replicate_residual,er,Nat.cast_mul,mul_assoc]
  have j := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n)
    (by exact_mod_cast mp : (1:ℝ) ≤ m))
  have e := err.trans (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ P.gain/2))
  rw [← Nat.cast_mul] at e
  obtain ⟨C,t,g⟩ := next_stage p (Nat.mul_pos np mp) r' dn h cp e
  rw [replicate_gain,eg] at g
  exact ⟨n,C,np,t,g⟩

#print axioms advance
end Block
end
end Aloha.Access
