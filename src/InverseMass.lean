import SharedOrigin

/-! Dominate the inverse mass by a single batch. The estimate uses
the length of its entire support once, independently of the number of
directions in the batch or of the number of possible old locations. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}

variable (A)

def yielded (d : P) (u : K) := if A.Valid then A.outflow d u else 0
def inflow (d : P) := ∑ u, A.w u * (A.replace d u).yielded d (A.loc d)
def candidates (d : P) := univ.filter (fun u =>
  (A.replace d u).Valid ∧ ((A.replace d u).batch d (A.loc d)).Nonempty)

theorem yielded_nn (d : P) (u : K) : 0 ≤ A.yielded d u := by
  unfold yielded
  split
  · exact outflow_nn _ _ _
  exact le_rfl

theorem inflow_nn (d : P) : 0 ≤ A.inflow d :=
  sum_nonneg fun u _ => mul_nonneg (A.wn u) (yielded_nn _ _ _)

variable {A} {d : P} {u v : K}

theorem mem_candidates : u ∈ A.candidates d ↔
    (A.replace d u).Valid ∧ ((A.replace d u).batch d (A.loc d)).Nonempty := by
  simp [candidates]

theorem no_inverse (h : u ∉ A.candidates d) :
    (A.replace d u).yielded d (A.loc d) = 0 := by
  unfold yielded
  split
  · rename_i a
    have e := not_nonempty_iff_eq_empty.mp (fun r => h (mem_candidates.mpr ⟨a,r⟩))
    rw [outflow,e,sum_empty]
  rfl

theorem no_candidates (h : ¬ (A.candidates d).Nonempty) : A.inflow d = 0 := by
  exact sum_eq_zero fun u _ => mul_eq_zero_of_right _ (no_inverse (fun e => h ⟨u,e⟩))

variable (endq : A.tape.Ends t)
  (m : u ∈ A.candidates d)
  (hi : ∀ v ∈ A.candidates d, (A.replace d v).batchValue d (A.loc d) ≤
    (A.replace d u).batchValue d (A.loc d))

include endq m hi in
theorem inverse_point {g : (A.replace d u).Arrow}
    (h : g ∈ (A.replace d u).batch d (A.loc d)) (v : K) :
    (A.replace d v).yielded d (A.loc d) ≤
      if v ∈ g.oldSet then (A.replace d u).batchValue d (A.loc d) / g.denom else 0 := by
  have a := (mem_candidates.mp m).1
  by_cases k : v ∈ A.candidates d
  · obtain ⟨b,f,f'⟩ := mem_candidates.mp k
    rw [if_pos (shared_measure endq a h b f').2.2, yielded, if_pos b]
    refine le_trans ?_ (div_le_div_of_nonneg_right (hi v k) g.denom_pos.le)
    rw [batchValue,sum_div]
    apply sum_le_sum
    intro w w'
    rw [← (shared_measure endq a h b w').2.1]
    exact div_le_div_of_nonneg_right (w.factor_le b) g.denom_pos.le
  rw [no_inverse k]
  split
  · exact div_nonneg (batchValue_nn _ _ _) g.denom_pos.le
  exact le_rfl

include endq m hi in
theorem inverse_mass : A.inflow d ≤ (A.replace d u).batchValue d (A.loc d) := by
  obtain ⟨g,h⟩ := (mem_candidates.mp m).2
  let c := (A.replace d u).batchValue d (A.loc d)
  have n : 0 ≤ c := batchValue_nn _ _ _
  calc
    _ ≤ ∑ v, A.w v * (if v ∈ g.oldSet then c/g.denom else 0) :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (inverse_point endq m hi h v) (A.wn v)
    _ = len A.w g.oldSet * (c/g.denom) := by
      simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,len,sum_mul]
    _ ≤ g.denom * (c/g.denom) := mul_le_mul_of_nonneg_right g.old_le
      (div_nonneg n g.denom_pos.le)
    _ = _ := mul_div_cancel₀ _ g.denom_pos.ne'

theorem best_inverse (endq : A.tape.Ends t) (h : (A.candidates d).Nonempty) :
    ∃ u ∈ A.candidates d, A.inflow d ≤ (A.replace d u).batchValue d (A.loc d) := by
  obtain ⟨u,m,hi⟩ := exists_max_image (A.candidates d)
    (fun v => (A.replace d v).batchValue d (A.loc d)) h
  exact ⟨u,m,inverse_mass endq m hi⟩

#print axioms inverse_mass
#print axioms best_inverse
end
end Aloha.Frame
