import AccessBlock
import BinChange

/-! A quantitative alternative to a binomial-to-Poisson limit.
For any Lipschitz reward g of the number of packets, compare the
actual residual with a Poisson variable of the same mean. Only the
variance of the bounded delivery count and the Poisson variance
enter the estimate. The two counts within a block may be dependent. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

theorem abs_quadratic (z D : ℝ) {c : ℝ} (p : 0 < c) :
    2 * D * |z| ≤ c * z^2 + D^2 / c := by
  have t := sq_nonneg (c * |z| - D)
  rw [sub_sq,mul_pow,sq_abs] at t
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  linarith only [t]

namespace Block
variable (B : Block) [Fintype L] {v : L → ℝ} {D c : ℝ} {g : ℕ → ℝ}

theorem mix_path (dn : 0 ≤ D) (p : 0 < c)
    (lip : ∀ i j, |g i - g j| ≤ 2*D * |(i:ℝ) - j|) (x : Multiset B.Key) (n : ℕ) :
    g n ≤ g (B.play.rest x).card + 3*(D^2 / c) +
      c*(B.play.delivered x - B.successes)^2 +
      c*((x.card:ℝ) - B.mass)^2 + c*((n:ℝ) - B.residual)^2 := by
  let a := (n:ℝ) - B.residual
  let b := B.play.delivered x - B.successes
  let z := B.mass - x.card
  have e : (n:ℝ) - (B.play.rest x).card = a + b + z := by
    unfold a b z residual
    linarith only [B.play.balance x]
  have h := (le_abs_self _).trans (lip n (B.play.rest x).card)
  rw [e] at h
  have u := abs_add_le (a+b) z
  have v := add_le_add_left (abs_add_le a b) |z|
  have t := h.trans (mul_le_mul_of_nonneg_left (u.trans v) (by positivity))
  have g₁ := abs_quadratic a D p
  have g₂ := abs_quadratic b D p
  have g₃ := abs_quadratic z D p
  rw [show z^2 = ((x.card:ℝ) - B.mass)^2 by unfold z; ring] at g₃
  linarith only [t,g₁,g₂,g₃]

theorem mix_bound (vn : 0 ≤ v) (eq : size v = B.residual)
    (dn : 0 ≤ D) (p : 0 < c) (bg : Bdd g)
    (lip : ∀ i j, |g i - g j| ≤ 2*D * |(i:ℝ) - j|) :
    avg v (fun y => g y.card) ≤
      avg B.w (fun x => g (B.play.rest x).card) + 3*(D^2 / c) +
      c * (B.mass + B.fluctuation + B.residual) := by
  let r := fun x => g (B.play.rest x).card
  let u := fun x => B.play.delivered x - B.successes
  let H := avg v fun y => g y.card
  let C := 3*(D^2 / c) + c * B.residual
  have h (x : Multiset B.Key) :
      H ≤ r x + C + c*(u x * u x) + c*((x.card:ℝ) - B.mass)^2 := by
    have z := avg_variance vn (bg.comp Multiset.card)
      (bdd_const (r x + 3*(D^2 / c) + c*(u x)^2 + c*((x.card:ℝ) - B.mass)^2))
      c (fun y => by rw [eq]; exact B.mix_path dn p lip x y.card)
    rw [avg_const,eq] at z
    unfold C H
    linarith only [z]
  have bu : Bdd u := B.play.wins_bdd.sub (bdd_const _)
  have br : Bdd r := bg.comp _
  have j := avg_variance B.wn (bdd_const H)
    ((br.add (bdd_const C)).add ((bdd_const c).mul (bu.mul bu))) c h
  rw [avg_const,avg_add B.wn (br.add (bdd_const C)) ((bdd_const c).mul (bu.mul bu)),
    avg_add B.wn br (bdd_const C),avg_const,avg_mul] at j
  have f : avg B.w (fun x => u x * u x) = B.fluctuation := by
    simp only [u,successes,fluctuation,variance,sq]
  rw [f] at j
  change H ≤ avg B.w r + _ + _
  unfold C at j
  unfold mass
  linarith only [j]

theorem reroute {I : Type} [Fintype I] {w : L → ℝ} (wn : 0 ≤ w)
    (eq : size (copies I w) = B.residual) {q : I × L → ℝ}
    (qn : 0 ≤ q) (qt : size q = 1) (e : ∀ k, copies I w k = size (copies I w) * q k)
    {f : Multiset L → ℝ} (dn : 0 ≤ D) (p : 0 < c) (b : ∀ x, |f x| ≤ D) :
    Fintype.card I * avg w f ≤
      avg B.w (fun x => draw q (B.play.rest x).card (together I f)) + 3*(D^2/c) +
        c*(B.mass + B.fluctuation + B.residual) := by
  have hf : Bdd f := ⟨D,dn,b⟩
  let g := fun n => draw q n (together I f)
  have bg : Bdd g := by
    obtain ⟨M,m,h⟩ := together_bdd I hf
    exact ⟨M,m,draw_bound qn qt h⟩
  have h := B.mix_bound (copies_nn I wn) eq dn p bg
    (nat_variation (g := g) (draw_diff qn qt (together_diff b)))
  unfold g at h
  rw [draw_mix (copies_nn I wn) e,together_mean I wn hf] at h
  exact h

#print axioms reroute
end Block
end
end Aloha.Access
