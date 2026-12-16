import ReserveKernel

/-! Conditional one-point deletion on a fixed public prefix. Freeness
protects collisions. Pending status protects all old clear slots. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x : Multiset K} {u : K}

omit [Fintype K] in
theorem refund_source (n : D.refund t w u x ≠ 0) :
    ∃ (P : Type) (fin : Fintype P) (loc : P → K) (v : P),
      loc v = u ∧ cloud ((@univ P fin).erase v) loc = x ∧
      Fresh (D.history loc) t v ∧ ¬Delivered (D.history loc) t v ∧
        ∃ i, i < t ∧ D.history loc i v ∧ @arity P fin (D.history loc) i = 3 := by
  by_contra r
  apply n
  apply le_antisymm _ (D.refund_range t w u x).1
  apply csSup_le (show (D.creditSet t w u x).Nonempty from ⟨0,.inl rfl⟩)
  rintro c (rfl|⟨P,fin,loc,v,g,h,rfl⟩)
  · exact le_rfl
  by_contra! e
  exact r ⟨P,fin,loc,v,g,h,@credit_trace P v (D.history loc) t (D.lengths w) fin e.ne'⟩

omit [Fintype K] in
theorem refund_slot (n : D.refund t w u x ≠ 0) :
    ∃ i, i < t ∧ u ∈ D.ask i ∧ Poisson.count (D.ask i) (u ::ₘ x) = 3 := by
  obtain ⟨P,fin,loc,v,rfl,rfl,_,_,i,l,m,e⟩ := refund_source n
  let : Fintype P := fin
  exact ⟨i,l,m,by rw [cloud_cons loc (mem_univ v),count_history,e]⟩

theorem refund_true (p : D.Represents t W) (n : D.refund t w u x ≠ 0) :
    W.TrueWord (u ::ₘ x) → W.TrueWord x := by
  obtain ⟨P,fin,loc,v,rfl,rfl,f,b,_⟩ := refund_source n
  let : Fintype P := fin
  have E := cloud_cons loc (mem_univ v)
  · intro j
    have m := p.sound _ (E ▸ j)
    have h := m.pending_iff.mpr b
    obtain ⟨a,d,_⟩ := (p.pending_true h).mp j
    refine ⟨a,d,(p.known _).mpr ?_⟩
    obtain ⟨k,pos,r⟩ := cloud_exists (cloud (univ.erase v) loc)
    obtain ⟨R⟩ := Erasure.exists_cloud D r.symm
    rw [← r]
    intro i s
    rw [count_history,← collision_arity]
    exact R.keep_busy f s.1 ((m.busy_iff s.1).mp s.2)

theorem Represents.refund_integral (p : D.Represents t W) (wn : 0 ≤ w) :
    W.integral w (pick (D.refund t w)) ≤ W.integral w (D.restored t w) := by
  rw [W.pick_integral wn (D.refund_bdd t w),Reference.Word.integral]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply U_mono wn (Bdd.sum_fin _ fun u _ => (bdd_const _).mul
    ((Bdd.indicator _).mul (D.refund_bdd t w u)))
    ((Bdd.indicator _).mul (D.restored_bounded _ _))
  intro z _
  rw [Tape.restored,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (ind W.TrueWord z)]
  apply mul_le_mul_of_nonneg_left _ (wn u)
  by_cases n : D.refund t w u z = 0
  · simp [n]
  refine mul_le_mul_of_nonneg_right ?_ (D.refund_range t w u z).1
  unfold ind
  have := refund_true p n
  split_ifs <;> norm_num
  tauto

#print axioms Represents.refund_integral
end
end Aloha.Tape
