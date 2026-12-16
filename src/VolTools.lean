import TightSet
import MeckeCompare

/-! Exact restrictions to a family, to its complement and to a
fixed population. The underlying counts retain multiplicities. -/
namespace Aloha.Poisson
open Finset Geometry
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] {w : K → ℝ} {a b : Multiset K → ℝ}

theorem Bdd.sub {A : Type} {f g : A → ℝ} (p : Bdd f) (q : Bdd g) :
    Bdd (fun x => f x-g x) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using p.add ((bdd_const (-1)).mul q)

theorem vol_minus (w : K → ℝ) (n : ℕ) (f g : Multiset K → ℝ) :
    vol w n (fun x => f x-g x) = vol w n f-vol w n g := by
  simp_rw [sub_eq_add_neg,← neg_one_mul (g _),vol_plus,vol_mul]
  ring

theorem U_minus (wn : 0 ≤ w) (p : Bdd a) (q : Bdd b) :
    U w (fun x => a x-b x) = U w a-U w b := by
  simp_rw [sub_eq_add_neg,← neg_one_mul (b _),U_plus wn p ((bdd_const (-1)).mul q),U_mul]
  ring

theorem size_cut (w : K → ℝ) (E : Finset K) :
    size (outside w (· ∈ E)) = size w-len w E := by
  have t := congrArg size (cut w E)
  rw [size_add,part_size] at t
  exact eq_sub_of_add_eq t

theorem len_size (wn : 0 ≤ w) (E : Finset K) : len w E ≤ size w :=
  len_le wn (subset_univ _)

theorem vol_avoids (w : K → ℝ) (P : K → Prop) (n : ℕ) (f : Multiset K → ℝ) :
    vol w n (fun x => ind (avoids P) x*f x) = vol (outside w P) n f := by
  induction n generalizing f with
  | zero => simp [vol,ind,avoids]
  | succ n ih =>
    rw [vol,vol]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases q : P k
    · have h : (fun x => ind (avoids P) (k ::ₘ x)*f (k ::ₘ x)) = (fun _ => (0:ℝ)) := by
        ext; simp [ind,avoids,q]
      rw [h,vol_const]
      simp [outside,q]
    have h : (fun x => ind (avoids P) (k ::ₘ x)*f (k ::ₘ x)) =
        (fun x => ind (avoids P) x*f (k ::ₘ x)) := by
      ext x
      simp only [ind,show avoids P (k ::ₘ x) ↔ avoids P x by simp [avoids,q]]
    rw [h,ih]
    simp [outside,q]

theorem U_avoids (w : K → ℝ) (P : K → Prop) (f : Multiset K → ℝ) :
    U w (fun x => ind (avoids P) x*f x) = U (outside w P) f :=
  tsum_congr fun _ => vol_avoids _ _ _ _

def meets (E : Finset K) (x : Multiset K) := ∃ k ∈ x, k ∈ E

theorem partition_E (wn : 0 ≤ w) (E : Finset K) (b : Bdd a) :
    U w a = U w (fun x => ind (meets E) x*a x) + U (outside w (· ∈ E)) a := by
  rw [← U_avoids,← U_plus wn ((Bdd.indicator _).mul b) ((Bdd.indicator _).mul b)]
  apply U_congr wn
  intro x _
  have g : avoids (· ∈ E) x ↔ ¬ meets E x := by simp [avoids,meets]
  by_cases q : meets E x <;> simp [ind,g,q]

theorem hit_volume (w : K → ℝ) (E : Finset K) (n : ℕ) :
    vol w n (ind (meets E)) = coeff (size w) n - coeff (size w-len w E) n := by
  have e : ind (meets E) = fun x => 1-ind (avoids (· ∈ E)) x := by
    funext x
    have g : avoids (· ∈ E) x ↔ ¬ meets E x := by simp [avoids,meets]
    by_cases q : meets E x <;> simp [ind,g,q]
  rw [e,vol_minus,vol_const,avoids_volume,vol_const,size_cut,one_mul,one_mul]

theorem two (w : K → ℝ) (f : Multiset K → ℝ) :
    vol w 2 f = (∑ k, w k*(∑ j, w j*f (k ::ₘ {j})))/2 := by
  rw [vol]
  simp only [one]
  norm_num

theorem trunc (wn : 0 ≤ w) (b : Bdd a) (N : ℕ) :
    U w a = ∑ n ∈ range N, vol w n a + ∑' n, vol w (n+N) a :=
  ((summable wn b).sum_add_tsum_nat_add N).symm

theorem fixed_n (wn : 0 ≤ w) (n : ℕ) (f : Multiset K → ℝ) :
    U w (fun x => if x.card = n then f x else 0) = vol w n f := by
  unfold U
  rw [tsum_eq_single n]
  · exact vol_congr wn fun x _ h => if_pos h
  intro k ne
  exact (vol_congr (g:=fun _ => 0) wn fun x _ h => if_neg (by omega)).trans (by rw [vol_const,zero_mul])

theorem restrict_level (wn : 0 ≤ w) (n : ℕ) (f : Multiset K → ℝ) :
    U w (fun x => ind (fun y => y.card = n) x*f x) = vol w n f := by
  simp only [ind,ite_mul,one_mul,zero_mul]
  exact fixed_n wn _ _

#print axioms hit_volume
end
end Aloha.Poisson
