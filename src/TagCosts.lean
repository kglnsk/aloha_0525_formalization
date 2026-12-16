import Qualification
namespace Aloha.Info.Cells
open Finset Clock Discrete Real
open scoped Classical
noncomputable section

variable {J I K : Type} [Fintype J] [Fintype K] {C : Cells J I K}
variable {n : ℕ} {x : J → K} {j : J} {i : I}

theorem no_self (g : C.Good x) (q : C.q x j i ≠ 0) : j ∉ (C.race x i).cells := by
  obtain ⟨_,e⟩ := choice_of_ne q
  simp [race,hit.mp (necessary g e).2.1]

theorem tagged (g : C.Good x) (q : C.q x j i ≠ 0) (hn : 0 < n) (r : Fin n) :
    C.q x j i / C.a j * bin (C.a j) n r.val *
      (C.race x i).clear (atEnd (C.a j) n (r.val+1)) ≤ pr (C.law n) (C.succeeds x j i r) := by
  let f := fun l => pr (C.draw n l) (C.right x j i r l)
  have e : f j = C.q x j i / C.a j * bin (C.a j) n r.val := by
    unfold f right
    simpa using C.draw_chosen x j i r
  let S := (C.race x i).cells
  have sub : S ⊆ univ.erase j := by
    intro l hl
    exact mem_erase.mpr ⟨fun h => no_self g q (h ▸ hl),mem_univ _⟩
  have eq : ∏ l ∈ S, f l = ∏ l ∈ univ.erase j, f l := by
    refine prod_subset sub (fun l h hl => ?_)
    have ne := (mem_erase.mp h).1
    exact (pr_all (m:=C.draw n l) (P:=C.right x j i r l) (fun _ =>
      by rw [right,if_neg ne,if_neg hl]; trivial)).trans (C.draw_one hn l)
  unfold law succeeds
  rw [rectangle _ (C.right x j i r),← mul_prod_erase _ f (mem_univ j),← eq,← e]
  apply mul_le_mul_of_nonneg_left _ (pr_nonneg (C.draw_nn j) _)
  have tn := end_nn (C.a j) n (r.val+1)
  apply prod_le_prod
  · intro l hl
    exact (exp_pos _).le.trans ((C.race x i).quietLower l hl _)
  intro l hl
  have ne := (mem_erase.mp (sub hl)).1
  unfold f right
  simpa only [if_neg ne,if_pos hl] using C.quiet x i l tn hn

def speed (C : Cells J I K) (x : J → K) (j : J) (i : I) :=
  C.d i + (C.a j - C.b x j)
def credit (C : Cells J I K) (x : J → K) (n : ℕ) (j : J) (i : I) :=
  C.q x j i * exp (-C.speed x j i * step (C.a j) n) *
    duration (C.speed x j i) (Normal.clock (C.a j))

theorem credit_le (g : C.Good x) (hn : 0 < n) (j : J) (i : I) :
    C.credit x n j i ≤ ∑ r : Fin n, pr (C.law n) (C.succeeds x j i r) := by
  by_cases q : C.q x j i = 0
  · rw [credit,q,zero_mul,zero_mul]
    exact sum_nonneg (fun _ _ => pr_nonneg C.law_nn _)
  have w : (C.race x i).width ≤ C.speed x j i-C.a j := by
    unfold speed
    linarith only [narrow g q]
  have wn : 0 ≤ (C.race x i).width :=
    sum_nonneg (fun l hl => (C.race x i).nonneg l hl)
  have ap := C.an j
  have dp : 0 < C.speed x j i := by linarith
  have pn : 0 ≤ C.q x j i/C.a j := div_nonneg
    (sum_nonneg (fun k _ => C.nn j k)) ap.le
  have f := mul_le_mul_of_nonneg_left (weighted ap dp hn) pn
  rw [mul_sum] at f
  apply le_trans _ (f.trans _)
  · unfold credit
    exact le_of_eq (by field_simp)
  refine sum_le_sum fun r _ => le_trans ?_ (tagged g q hn r)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg pn (bin_nn ap _ _))
  apply le_trans _ ((C.race x i).exclusion _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg w) (end_nn _ _ _))

theorem lower [Fintype I] (g : C.Good x) (hn : 0 < n) :
    (∑ j, ∑ i, C.credit x n j i) ≤
      ∑ s, C.law n s * (Bits.forcedSet (Bits.feasible (C.tests x s)) (C.order s) (fun _ => false)).card := by
  have r := sum_le_sum (s:=univ) (fun j _ =>
    (sum_le_sum (s:=univ) (fun i _ => credit_le g hn j i)).trans (C.covered x j n))
  apply r.trans
  simp_rw [pr_ite]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  unfold pinned Bits.forcedSet
  rw [← sum_boole,mul_sum]
  exact sum_le_sum fun j _ => by simp [mul_ite]

#print axioms lower
end
end Aloha.Info.Cells
