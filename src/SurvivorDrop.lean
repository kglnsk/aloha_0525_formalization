import SurvivorPrices

/-! Conditional price of a survivor for fixed remaining points and
fixed delivered partner. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] {D : Tape K} {t i : ℕ} {W : Reference.Word K J I}
  {w : K → ℝ} {k : K} {x : Multiset K}

theorem solo_cut (a : D.anchor t i k x) (q : Poisson.count (D.ask t) x ≤ 1)
    (u : ∀ l ∈ D.soloSet t i x, W.TrueWord (k ::ₘ l ::ₘ x)) (w : K → ℝ) :
    (∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) * D.soloLoss t i w k l x)) =
    survivor (len w (D.soloSet t i x \ D.ask t) + len w (D.soloSet t i x ∩ D.ask t)) -
      survivor (len w (D.soloSet t i x \ D.ask t)) := by
  rw [sum_on (D.soloSet t i x) _ (by intro l e; simp [soloLoss,alone,e]),← sum_cut]
  apply sum_congr rfl
  intro l e
  simp [ind,u l e,soloLoss,alone,a,e,q]

theorem solo_cover (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w)
    (a : D.anchor t i k x) (q : Poisson.count (D.ask t) x ≤ 1)
    (u : ∀ l ∈ D.soloSet t i x, W.TrueWord (k ::ₘ l ::ₘ x)) :
    (∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) * D.soloLoss t i w k l x)) ≤
    ∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) *
      (D.soloPaid t i W w k l x + D.insertFund t i w k l x)) := by
  rw [solo_cut a q u]
  let S := D.soloSet t i x
  let B := D.ask t
  let r := len w (S \ B)
  let v := len w (S ∩ B)
  let M := if Poisson.count B x = 0 then survivorRate v + r*(solo/rad) else solo
  have n : 0 ≤ v := len_nn wn _
  have g : 0 ≤ r := len_nn wn _
  have h := survivorDrop n g
  apply le_trans (b:=v*M)
  · unfold M
    split
    · refine h.2.trans (le_of_eq ?_)
      rw [mul_add,Box.survivor_eq]
      ring
    exact h.1.trans_eq (mul_comm _ _)
  apply sum_low (S:=S) (B:=B) wn
  · intro l b
    have e : ¬(D.alone t i k l x ∧ l ∈ D.ask t) :=
      fun z => b (mem_inter.mpr ⟨z.1.2,z.2⟩)
    simp only [soloPaid,insertFund,← and_assoc,e, false_and,↓reduceIte,
      add_zero,mul_zero]
  intro l b
  obtain ⟨d,f⟩ := mem_inter.mp b
  have b' : D.alone t i k l x := ⟨a,d⟩
  have g' : l ∈ D.ask t := f
  simp only [ind,if_pos (u l d),one_mul,soloPaid,insertFund,b',g',q,true_and,if_true]
  by_cases e : Poisson.count (D.ask t) x = 0
  · rw [if_pos e,if_pos e,show M = survivorRate v + r*(solo/rad) by simp [M,B,e]]
    exact add_le_add_left (rate_mono n (b'.width p wn c e f)) _
  simp [e,M,B]

theorem Represents.one_survivor (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w)
    (i : ℕ) (k : K) (x : Multiset K) :
    (∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) * D.soloLoss t i w k l x)) ≤
    ∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) *
      (D.soloPaid t i W w k l x + D.insertFund t i w k l x)) := by
  by_cases e : D.anchor t i k x ∧ Poisson.count (D.ask t) x ≤ 1 ∧
      ∃ l ∈ D.soloSet t i x, W.TrueWord (k ::ₘ l ::ₘ x)
  · exact solo_cover p c wn e.1 e.2.1 (p.solo_density e.1 e.2.2)
  apply sum_le_sum
  intro l _
  by_cases g : W.TrueWord (k ::ₘ l ::ₘ x)
  · have z : ¬(D.alone t i k l x ∧ Poisson.count (D.ask t) x ≤ 1) :=
      fun h => e ⟨h.1.1,h.2,l,h.1.2,g⟩
    rw [soloLoss,if_neg z,mul_zero,mul_zero]
    exact mul_nonneg (wn l) (mul_nonneg (by simp [ind,g])
      (add_nonneg (solo_paid_range wn _ _ _).1 (insert_range wn _ _ _).1))
  simp [ind,g]

#print axioms Represents.one_survivor
end
end Aloha.Tape
