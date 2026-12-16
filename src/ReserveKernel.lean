import ReserveDebit

/-! A label-free kernel for the one-point formula. It bounds every
labelling before erasure and is itself bounded by the restoring cost
in every labelling afterwards. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x : Multiset K} {u : K}

def creditSet (D : Tape K) (t : ℕ) (w : K → ℝ) (u : K) (x : Multiset K) : Set ℝ :=
  {c | c = 0 ∨ ∃ (P : Type) (fin : Fintype P) (loc : P → K) (v : P),
    loc v = u ∧ cloud ((@univ P fin).erase v) loc = x ∧
    c = @credit P fin (D.history loc) (D.lengths w) t v}

def refund (D : Tape K) (t : ℕ) (w : K → ℝ) (u : K) (x : Multiset K) :=
  sSup (D.creditSet t w u x)

def restored (D : Tape K) (t : ℕ) (w : K → ℝ) (x : Multiset K) :=
  ∑ u, w u * D.refund t w u x

omit [Fintype K] in
theorem credit_bound {c : ℝ} (p : c ∈ D.creditSet t w u x) : c ≤ mu+nu+rho := by
  rcases p with rfl|⟨P,fin,loc,v,_,_,rfl⟩
  · norm_num [mu,nu,phi,J,xi,delta,rho]
  exact @credit_le P fin _ _ _ _

omit [Fintype K] in
theorem refund_mem {c : ℝ} (p : c ∈ D.creditSet t w u x) : c ≤ D.refund t w u x :=
  le_csSup ⟨mu+nu+rho,fun _ h => credit_bound h⟩ p

omit [Fintype K] in
theorem refund_range (D : Tape K) (t : ℕ) (w : K → ℝ) (u : K) (x : Multiset K) :
    0 ≤ D.refund t w u x ∧ D.refund t w u x ≤ mu+nu+rho :=
  ⟨refund_mem (.inl rfl),csSup_le ⟨0,.inl rfl⟩ (fun _ h => credit_bound h)⟩

omit [Fintype K] in
theorem refund_bdd (D : Tape K) (t : ℕ) (w : K → ℝ) (u : K) : Bdd (D.refund t w u) :=
  bdd_range (by norm_num [mu,nu,phi,J,xi,delta,rho]) (D.refund_range t w u)

theorem restored_bounded (D : Tape K) (t : ℕ) (w : K → ℝ) : Bdd (D.restored t w) :=
  Bdd.sum_fin _ fun u _ => (bdd_const _).mul (D.refund_bdd t w u)

omit [Fintype K] in
theorem credit_le_pick [Fintype P] (D : Tape K) (t : ℕ) (w : K → ℝ) (loc : P → K) :
    depositCost (D.history loc) (D.lengths w) t ≤ pick (D.refund t w) (cloud univ loc) := by
  rw [deposit_credits,cloud_pick]
  exact sum_le_sum fun v _ => refund_mem (.inr ⟨P,inferInstance,loc,v,rfl,rfl,rfl⟩)

theorem refund_reduced [Fintype Q] (A : Frame Q K t) (u : K) :
    A.tape.refund t A.w u A.z ≤ A.restoring u := by
  apply csSup_le (show (A.tape.creditSet t A.w u A.z).Nonempty from ⟨0,.inl rfl⟩)
  rintro c (rfl|⟨P,fin,loc,v,rfl,h,rfl⟩)
  · exact A.restoring_nn _
  let : Fintype P := fin
  obtain ⟨R⟩ := Erasure.exists_cloud A.tape h
  exact add_le_add (increase_le (sum_nonneg fun x _ => A.role_nn (loc v) x)
    (fun _ _ _ _ g _ => Frame.offer_sum (A:=A) R g))
    (supplement_le (A.last_nn _) (fun _ _ _ g f _ => Frame.final_sum (A:=A) R g f))

theorem restored_le [Fintype Q] (A : Frame Q K t) :
    A.tape.restored t A.w A.z ≤ A.restoredCost :=
  (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (refund_reduced A u) (A.wn u)).trans
    A.restore_bound

#print axioms credit_le_pick
#print axioms restored_le
end
end Aloha.Tape
