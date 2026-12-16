import Triangles
import Rates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The weighted triangle bound, with no bound on the number of groups.
Merging two edges never used together is justified by an exact identity. -/
namespace Aloha.Groups
open Classical Finset
noncomputable section
variable {G E : Type}

def move (w : E → ℝ) (u v : E) (x : E) : ℝ :=
  if x = u then w u + w v else if x = v then 0 else w x

def mass (K : Finset (Finset E)) (w : E → ℝ) := ∑ T ∈ K, ∏ e ∈ T, w e

def Supported (S : Finset E) (w : E → ℝ) := ∀ e, e ∉ S → w e = 0

variable {K : Finset (Finset E)} {S : Finset E} {w : E → ℝ} {u v : E}

theorem move_nonneg (nn : ∀ e, 0 ≤ w e) (u v : E) : ∀ e, 0 ≤ move w u v e := by
  intro e
  unfold move
  split
  · exact add_nonneg (nn _) (nn _)
  · split
    · exact le_rfl
    · exact nn _

theorem move_support [DecidableEq E] (sup : Supported S w) (hu : u ∈ S) (ne : u ≠ v) :
    Supported (S.erase v) (move w u v) := by
  intro e he
  simp only [mem_erase] at he
  unfold move
  split
  · grind
  · split
    · rfl
    · exact sup _ (by grind)

theorem move_total [DecidableEq E] (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) (w : E → ℝ) :
    (∑ e ∈ S.erase v, move w u v e) = ∑ e ∈ S, w e := by
  have he : u ∈ S.erase v := mem_erase.mpr ⟨ne,hu⟩
  have eq : ∑ e ∈ (S.erase v).erase u, move w u v e = ∑ e ∈ (S.erase v).erase u, w e := by
    apply sum_congr rfl
    intro e m
    simp only [mem_erase] at m
    simp [move,m.1,m.2.1]
  rw [← sum_erase_add _ _ he,eq,sum_erase_eq_sub he,sum_erase_eq_sub hv]
  simp only [move,if_true]
  ring

theorem move_product (T : Finset E) (w : E → ℝ) (u v : E)
    (n : ¬(u ∈ T ∧ v ∈ T)) :
    (w u+w v) * (∏ x ∈ T, w x) =
    w u * (∏ x ∈ T, move w u v x) + w v * (∏ x ∈ T, move w v u x) := by
  have eq : ∀ (a b : E), b ∉ T →
      (∏ x ∈ T.erase a, move w a b x) = ∏ x ∈ T.erase a, w x := by
    intro a b hb
    apply prod_congr rfl
    intro x h
    obtain ⟨xa,hx⟩ := mem_erase.mp h
    have xb : x ≠ b := fun e => hb (e ▸ hx)
    simp [move,xa,xb]
  by_cases hu : u ∈ T
  · have nv : v ∉ T := fun hv => n ⟨hu,hv⟩
    have ne : u ≠ v := fun h => nv (h ▸ hu)
    rw [prod_eq_zero hu (by simp [move,ne] : move w v u u = 0),
        ← prod_erase_mul _ w hu,← prod_erase_mul _ (move w u v) hu,eq u v nv]
    simp only [move,if_true]
    ring
  by_cases hv : v ∈ T
  · have ne : v ≠ u := fun h => hu (h ▸ hv)
    rw [prod_eq_zero hv (by simp [move,ne] : move w u v v = 0),
        ← prod_erase_mul _ w hv,← prod_erase_mul _ (move w v u) hv,eq v u hu]
    simp only [move,if_true]
    ring
  have e := eq u v hv
  have f := eq v u hu
  rw [erase_eq_of_notMem hu] at e
  rw [erase_eq_of_notMem hv] at f
  rw [e,f,add_mul]

theorem move_mass (K : Finset (Finset E)) (w : E → ℝ) (u v : E)
    (apart : ∀ T ∈ K, ¬(u ∈ T ∧ v ∈ T)) :
    (w u + w v)*mass K w =
    w u*mass K (move w u v) + w v*mass K (move w v u) := by
  simp only [mass,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun T h => move_product T w u v (apart T h))

/-- Arithmetic–geometric mean for three nonnegative reals. -/
theorem productThree (x y z c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (le : x+y+z ≤ c) : x*(y*z) ≤ (c/3)^3 := by
  have a : x*(y*z) ≤ ((x+y+z)/3)^3 := by
    have id : ((x+y+z)/3)^3 - x*(y*z) =
        z*(x-y)^2/4 + (x+y-2*z)^2*(x+y+z/4)/27 := by ring
    exact sub_nonneg.mp (by rw [id]; positivity)
  exact a.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)

theorem vanished (sup : Supported S w) {F : Finset E} (h : ¬ F ⊆ S) :
    ∏ e ∈ F, w e = 0 := by
  obtain ⟨e,m,n⟩ := not_subset.mp h
  exact prod_eq_zero m (sup e n)

theorem oneTriangle {F : Face G} {S : Face G} {w : Edge G → ℝ}
    (tr : Triangle F) (sub : F ⊆ S) (nn : ∀ e, 0 ≤ w e) :
    ∏ e ∈ F, w e ≤ ((∑ e ∈ S, w e) / 3)^3 := by
  have le := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun i _ _ => nn i)
  obtain ⟨e,f,g,ef,eg,fg,rfl⟩ := card_eq_three.mp tr.size
  have ne : e ∉ ({f,g} : Face G) := by simp [ef,eg]
  rw [prod_insert ne,prod_pair fg]
  rw [sum_insert ne,sum_pair fg,← add_assoc] at le
  exact productThree _ _ _ _ (nn _) (nn _) (nn _) le

theorem triangleMass (K : Finset (Face G)) (tri : ∀ F ∈ K, Triangle F)
    (S : Face G) (w : Edge G → ℝ) (nn : ∀ e, 0 ≤ w e) (sup : Supported S w) :
    mass K w ≤ ((∑ e ∈ S, w e)/3)^3 := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases zero : ∃ e ∈ S, w e = 0
    · obtain ⟨e,he,hz⟩ := zero
      have sub : Supported (S.erase e) w := by
        intro x hx
        by_cases eq : x = e
        · exact eq.symm ▸ hz
        · exact sup x (fun p => hx (mem_erase.mpr ⟨eq,p⟩))
      have l := ih _ (erase_ssubset he) w nn sub
      rwa [sum_erase_eq_sub he,hz,sub_zero] at l
    by_cases bad : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬Meet u v
    · obtain ⟨u,hu,v,hv,ne,n⟩ := bad
      have apart : ∀ F ∈ K, ¬(u ∈ F ∧ v ∈ F) :=
        fun F h b => n ((tri F h).meet b.1 b.2)
      have a := ih _ (erase_ssubset hv) _ (move_nonneg nn u v) (move_support sup hu ne)
      have b := ih _ (erase_ssubset hu) _ (move_nonneg nn v u) (move_support sup hv ne.symm)
      rw [move_total hu hv ne] at a
      rw [move_total hv hu ne.symm] at b
      have pos : 0 < w u := lt_of_le_of_ne (nn u) (fun e => zero ⟨u,hu,e.symm⟩)
      apply (mul_le_mul_iff_right₀ (add_pos_of_pos_of_nonneg pos (nn v))).mp
      rw [move_mass K w u v apart,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a (nn u)) (mul_le_mul_of_nonneg_left b (nn v))
    by_cases some : ∃ F ∈ K, F ⊆ S
    · obtain ⟨F,hF,sub⟩ := some
      have unique : ∀ A ∈ K, A ≠ F → ∏ e ∈ A, w e = 0 := by
        intro A hA ne
        apply vanished sup
        intro a
        apply ne
        apply (tri A hA).complete (tri F hF)
        intro u hu v hv
        by_cases e : u = v
        · subst v
          exact (tri A hA).meet hu hu
        · exact Classical.byContradiction fun n => bad ⟨u,a hu,v,sub hv,e,n⟩
      unfold mass
      rw [sum_eq_single_of_mem F hF unique]
      exact oneTriangle (tri F hF) sub nn
    · have h : mass K w = 0 := sum_eq_zero
        (fun F hF => vanished sup (fun sub => some ⟨F,hF,sub⟩))
      have pos : 0 ≤ ∑ e ∈ S, w e := sum_nonneg (fun e _ => nn e)
      rw [h]
      positivity

#print axioms move_mass
#print axioms triangleMass
end
end Aloha.Groups
