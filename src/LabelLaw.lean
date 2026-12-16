import AllTickets
import Mathlib.Data.Fintype.Pi

/-! Ordered samples at fixed population size. A change of one
coordinate is a measure-preserving permutation of the sample and one
additional atom, including the diagonal and atoms of zero weight. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K P : Type} [Fintype P] {w : K → ℝ}

def iid (w : K → ℝ) (loc : P → K) := ∏ d, w (loc d)

theorem iid_nn (wn : 0 ≤ w) (loc : P → K) : 0 ≤ iid w loc :=
  prod_nonneg fun _ _ => wn _

theorem iid_lives {loc : P → K} (h : iid w loc ≠ 0) : lives w (cloud univ loc) := by
  intro k m z
  obtain ⟨i,hi,rfl⟩ := cloud_mem.mp m
  exact h (prod_eq_zero hi z)

def switchAt (d : P) (a : (P → K) × K) := (Function.update a.1 d a.2, a.1 d)

omit [Fintype P] in
theorem switch_twice (d : P) : Function.Involutive (switchAt (K:=K) d) := by
  rintro ⟨loc,u⟩
  simp [switchAt]

theorem switch_weight (w : K → ℝ) (d : P) (loc : P → K) (u : K) :
    iid w loc * w u = iid w (Function.update loc d u) * w (loc d) := by
  have e : (∏ x ∈ univ.erase d, w (Function.update loc d u x)) =
      ∏ x ∈ univ.erase d, w (loc x) :=
    prod_congr rfl fun x m => by rw [Function.update_of_ne (mem_erase.mp m).1]
  rw [iid,iid,← prod_erase_mul _ _ (mem_univ d),← prod_erase_mul univ
    (fun x => w (Function.update loc d u x)) (mem_univ d),e,Function.update_self]
  ring

variable [Fintype K]

theorem switch_sum (w : K → ℝ) (d : P) (f : (P → K) → K → ℝ) :
    (∑ loc, iid w loc * ∑ u, w u * f loc u) =
      ∑ loc, iid w loc * ∑ u, w u * f (Function.update loc d u) (loc d) := by
  simp only [mul_sum,← mul_assoc]
  let g := fun a : (P → K) × K => iid w a.1 * w a.2 * f a.1 a.2
  let h := fun a : (P → K) × K =>
    iid w a.1 * w a.2 * f (Function.update a.1 d a.2) (a.1 d)
  have e := Fintype.sum_equiv (Function.Involutive.toPerm _ (switch_twice (K:=K) d))
    h g (fun a => congrArg (· * f (Function.update a.1 d a.2) (a.1 d)) (switch_weight w d a.1 a.2))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  exact e.symm

omit [Fintype K] in
theorem cloud_succ {n : ℕ} (a : K × (Fin n → K)) :
    cloud univ (Fin.consEquiv (fun _ : Fin (n+1) => K) a) = a.1 ::ₘ cloud univ a.2 := by
  simp only [cloud,Fin.univ_val_map,List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem ordered_vol (w : K → ℝ) (n : ℕ) (f : Multiset K → ℝ) :
    vol w n f = (∑ loc : Fin n → K, iid w loc * f (cloud univ loc)) / n.factorial := by
  induction n generalizing f with
  | zero => simp [vol,iid,cloud]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => K)
    have h := Fintype.sum_equiv e (fun a => w a.1 * (iid w a.2 * f (a.1 ::ₘ cloud univ a.2)))
      (fun loc => iid w loc * f (cloud univ loc)) (fun a => by
        rw [show cloud univ (e a) = _ from cloud_succ a,iid,iid,Fin.prod_univ_succ
          (fun i => w (e a i))]
        simp [e,mul_assoc])
    rw [vol,← h,Fintype.sum_prod_type,Nat.factorial_succ]
    simp_rw [ih,← mul_div_assoc,← sum_div,← mul_sum]
    push_cast
    rw [div_div, mul_comm (n.factorial:ℝ)]

#print axioms ordered_vol
#print axioms switch_sum
end
end Aloha.Poisson
