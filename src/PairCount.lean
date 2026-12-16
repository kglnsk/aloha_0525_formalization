import LocalLaw

/-! No population cutoff is needed for one old origin: even on
the first-row extension its two positions exhaust the old query. -/
namespace Aloha.Poisson
open Geometry Finset
open scoped Classical
noncomputable section

variable {K : Type} (S : Finset K)

def onlyTwo (k j : K) (y : Multiset K) :=
  k ∈ S ∧ j ∈ S ∧ count S y = 0

theorem pick_mass (x : Multiset K) :
    pick (fun k _ => if k ∈ S then (1:ℝ) else 0) x = count S x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons k x ih =>
    rw [pick_cons,ih,count_one]
    by_cases q : k ∈ S <;> simp [q,add_comm]

theorem two_mass (x : Multiset K) :
    pairs (fun k j y => if onlyTwo S k j y then (1:ℝ) else 0) x =
      if count S x = 2 then 2 else 0 := by
  have one (k : K) (hk : k ∈ x) :
      pick (fun j y => if onlyTwo S k j y then (1:ℝ) else 0) (x.erase k) =
        if count S x = 2 ∧ k ∈ S then 1 else 0 := by
    have r := count_one S k (x.erase k)
    rw [Multiset.cons_erase hk] at r
    split
    · rename_i h
      rw [if_pos h.2] at r
      have u : count S (x.erase k) = 1 := by omega
      refine Eq.trans (pick_congr (g:=fun j _ => if j ∈ S then 1 else 0) ?_) ?_
      · intro j hj
        have a := count_one S j ((x.erase k).erase j)
        rw [Multiset.cons_erase hj] at a
        by_cases q : j ∈ S
        · rw [if_pos q] at a
          simp [onlyTwo,h.2,q,show count S ((x.erase k).erase j) = 0 by omega]
        simp [onlyTwo,q]
      rw [pick_mass,u,Nat.cast_one]
    · rename_i h
      refine Eq.trans (pick_congr (g:=fun _ _ => 0) ?_) ?_
      · intro j hj
        have a := count_one S j ((x.erase k).erase j)
        rw [Multiset.cons_erase hj] at a
        apply if_neg
        rintro ⟨p,q,z⟩
        rw [if_pos p] at r
        rw [if_pos q] at a
        exact h ⟨by omega,p⟩
      simp [pick_constant]
  rw [pairs,pick_congr (g:=fun k _ => if count S x = 2 ∧ k ∈ S then 1 else 0) one]
  by_cases e : count S x = 2
  · simp only [e,true_and,if_true,pick_mass,Nat.cast_ofNat]
  simp [e,pick_constant]

theorem pairs_mono {f g : K → K → Multiset K → ℝ} (h : ∀ k j x, f k j x ≤ g k j x)
    (x : Multiset K) : pairs f x ≤ pairs g x :=
  pick_mono (fun k _ => pick_mono fun j _ => h k j _)

theorem pairs_scale (c : ℝ) (g : K → K → Multiset K → ℝ) (x : Multiset K) :
    pairs (fun k j y => c*g k j y) x = c*pairs g x := by
  rw [pairs,pairs,← pick_scale]
  exact pick_congr fun k _ => pick_scale c (g k) _

theorem pair_bound {g : K → K → Multiset K → ℝ} {M : ℝ} (hn : 0 ≤ M)
    (h : ∀ k j x, |g k j x| ≤ M) (q : ∀ k j x, g k j x ≠ 0 → onlyTwo S k j x)
    (x : Multiset K) : |pairs g x| ≤ 2*M := by
  let f := fun k j x => if onlyTwo S k j x then (1:ℝ) else 0
  have u (k j : K) (y : Multiset K) : (-M)*f k j y ≤ g k j y ∧ g k j y ≤ M*f k j y := by
    by_cases e : onlyTwo S k j y
    · simpa only [f,if_pos e,mul_one] using abs_le.mp (h k j y)
    have z := not_ne_iff.mp (mt (q k j y) e)
    simp [f,e,z]
  have v := pairs_mono (f:=fun k j y => (-M)*f k j y) (g:=g) (fun k j y => (u k j y).1) x
  have t := pairs_mono (g:=fun k j y => M*f k j y) (f:=g) (fun k j y => (u k j y).2) x
  rw [pairs_scale,two_mass] at v t
  apply abs_le.mpr
  split at v <;> rename_i z <;> simp only [z,if_false,if_true] at t <;> constructor <;> linarith

end
end Aloha.Poisson
