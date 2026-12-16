import RefundSize

/-! Role-by-role upper bounds for the reduced history. The caller can
supply any common subset of all old pair queries of that role. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K : Type} [Fintype K] {t : ℕ} {A : Frame Q K t} {x y d : Q}

variable {S : Finset K}

theorem pi_nonneg (b : ℝ) : 0 ≤ Scalar.Pi b :=
  mul_nonneg mupos.le (sub_nonneg.mpr ((min_le_right b y0).trans (by norm_num [y0,L])))

theorem pi_anti {b c : ℝ} (e : b ≤ c) : Scalar.Pi c ≤ Scalar.Pi b :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_min e le_rfl) _) mupos.le

theorem pi_cap {b : ℝ} (n : 0 ≤ b) : Scalar.Pi b ≤ lamR :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (le_min n (by norm_num [y0]))) mupos.le

theorem reserved_nn (A : Frame Q K t) (x : Q) : 0 ≤ A.reserved x := by
  unfold reserved
  split
  · exact add_nonneg (pi_nonneg _) (mul_nonneg (A.add_range _).1 (by norm_num [L2]))
  exact le_rfl

theorem reserved_full (A : Frame Q K t) (x : Q) : A.reserved x ≤ W := by
  unfold reserved
  split
  · exact add_le_add (pi_cap (len_nn A.wn _))
      (mul_le_mul_of_nonneg_right (A.add_range _).2 (by norm_num [L2]))
  norm_num [W,lamR,mu,nu,phi,J,xi,delta,L,L2]

theorem reserved_none (h : ¬Backed A.H t x) : A.reserved x = 0 :=
  if_neg (fun p => h p.2)

theorem reserved_fresh (h : Fresh A.H t x) : A.reserved x = 0 :=
  reserved_none (fun p => p.notFresh h)

theorem reserved_pi (n : ¬Enhanced A.H t x) (q : S ⊆ A.B)
    (g : ∀ i, i < t → ∀ d, Time.Pair A.H i x d → S ⊆ A.tape.ask i) :
    A.reserved x ≤ Scalar.Pi (len A.w S) := by
  rw [reserved,addRate,if_neg n,zero_mul,add_zero]
  split
  · exact pi_anti (len_le A.wn (fun k m => mem_inter.mpr
      ⟨A.mem_region.mpr fun i l d r => g i l d r m,q m⟩))
  exact pi_nonneg _

theorem reserved_ordinary (n : ¬Enhanced A.H t x) : A.reserved x ≤ lamR := by
  rw [reserved,addRate,if_neg n,zero_mul,add_zero]
  split
  · exact pi_cap (len_nn A.wn _)
  norm_num [lamR,mu,L]

omit [Fintype K] in
theorem last_cap (A : Frame Q K t) : A.lastBill ≤ (delta-beta)*L := by
  unfold lastBill
  split
  · exact le_rfl
  norm_num [delta,beta,L]

variable [Fintype Q]

theorem restored_pair (p : Time.Pair A.H t x y) :
    A.restoredCost = A.reserved x + A.reserved y + A.lastBill := by
  have e : (∑ z, A.reserved z) = ∑ z ∈ ({x,y} : Finset Q), A.reserved z := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro z _ h
    apply if_neg
    rintro ⟨⟨b,r⟩,_⟩
    exact h (by simpa using (p.mem z).mp r.left)
  simp [restoredCost,e,p.ne]

theorem restored_not_pair (e : arity A.H t ≠ 2) : A.restoredCost = 0 := by
  have h : ∀ x, ¬BackedAt A.H t x := fun _ ⟨⟨_,q⟩,_⟩ => e q.arity
  have n : ¬LastPaid A.H t := fun ⟨_,_,_,q,_⟩ => e q.arity
  simp [restoredCost,reserved,h,lastBill,n]

theorem restored_new (p : Time.Pair A.H t x y) (n : ¬Earlier A.H t x y) :
    A.restoredCost = A.reserved x + A.reserved y := by
  rw [restored_pair p,lastBill,if_neg (fun e => n (e.repeated p)),add_zero]

theorem restored_mixed (p : Time.Pair A.H t x y) (f : Fresh A.H t y) :
    A.restoredCost = A.reserved x := by
  rw [restored_new p (fun e => f.earlier e.flip),reserved_fresh f,add_zero]

#print axioms reserved_pi
#print axioms restored_mixed
end
end Aloha.Frame
