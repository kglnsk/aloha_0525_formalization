import PoissonOps
import ReferenceWeights

/-! Any increasing condition on the interior configurations satisfies
the allowed-mass alternative of the reference one-step lemma. -/
namespace Aloha.Poisson
open Reference Finset Real
open scoped Classical
noncomputable section

variable {K : Type}

def Up (E : Multiset K → Prop) : Prop := ∀ x y, E x → E (x+y)
def avoids (P : K → Prop) (x : Multiset K) : Prop := ∀ k ∈ x, ¬ P k
def outside (w : K → ℝ) (P : K → Prop) (k : K) := if P k then 0 else w k

variable [Fintype K] {w : K → ℝ} {E : Multiset K → Prop}

theorem avoids_volume (w : K → ℝ) (P : K → Prop) (n : ℕ) :
    vol w n (ind (avoids P)) = vol (outside w P) n (fun _ => 1) := by
  induction n with
  | zero => simp [vol,ind,avoids]
  | succ n ih =>
    rw [vol,vol]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases q : P k
    · have h : (fun x => ind (avoids P) (k ::ₘ x)) = (fun _ => (0:ℝ)) := by
        ext; simp [ind,avoids,q]
      rw [h,vol_const]
      simp [outside,q]
    have h : (fun x => ind (avoids P) (k ::ₘ x)) = ind (avoids P) := by
      ext x
      by_cases r : avoids P x <;> simp [ind,r,show avoids P (k ::ₘ x) ↔ avoids P x by simp [avoids,q]]
    rw [h,ih]
    simp [outside,q]

theorem avoids_mass (w : K → ℝ) (P : K → Prop) :
    U w (ind (avoids P)) = exp (size (outside w P)) := by
  rw [show U w (ind (avoids P)) = U (outside w P) (fun _ => 1)
    from tsum_congr fun n => avoids_volume w P n,U_const,one_mul]

theorem avoid_size (w : K → ℝ) (E : Multiset K → Prop) :
    size (outside w (fun k => E {k})) = size w - vol w 1 (ind E) := by
  rw [one,size,size,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by by_cases h : E {k} <;> simp [outside,ind,h]

theorem upward_lower (wn : 0 ≤ w) (g : Up E) :
    exp (size w)*(1-exp (-(vol w 1 (ind E)))) ≤ U w (ind E) := by
  let P := fun k => E {k}
  have l (x : Multiset K) : 1 ≤ ind E x + ind (avoids P) x := by
    by_cases p : avoids P x
    · have t : ind (avoids P) x = 1 := if_pos p
      linarith only [t,ind_nn E x]
    have e : ∃ k ∈ x, E {k} := by simpa [avoids,P] using p
    obtain ⟨k,h,r⟩ := e
    obtain ⟨y,e⟩ := Multiset.exists_cons_of_mem h
    have q : E x := e ▸ (by simpa using g {k} y r)
    simp [ind,p,q]
  have z := U_mono wn (bdd_const 1)
    ((Bdd.indicator E).add (Bdd.indicator (avoids P))) (fun x _ => l x)
  rw [U_const,one_mul,U_plus wn (Bdd.indicator E) (Bdd.indicator (avoids P)),
    avoids_mass,avoid_size,sub_eq_add_neg,exp_add] at z
  linarith

theorem admissible_masses (wn : 0 ≤ w) (g : Up E) :
    Allowed (size w) (ind E 0) (vol w 1 (ind E)) (rest w (ind E)) := by
  by_cases q : E 0
  · have eq : ind E = fun _ => 1 := by
      ext x
      exact if_pos (by simpa using g 0 x q)
    rw [eq,rest_const wn,vol_const]
    exact .inl ⟨rfl,by simp [coeff],rfl⟩
  have p : ind E 0 = 0 := if_neg q
  have l := upward_lower wn g
  rw [pieces wn (Bdd.indicator _),p,zero_add] at l
  refine .inr ⟨p,vol_nn wn _ (fun x _ _ => ind_nn E x),?_,l⟩
  rw [one,size]
  refine sum_le_sum fun k _ => ?_
  unfold ind
  split
  · simp
  simpa using wn k

#print axioms admissible_masses
end
end Aloha.Poisson
