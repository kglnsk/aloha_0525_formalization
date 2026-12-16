import IndependentPart

/-! Any finite number of independent copies. The first and centered
second moments of their total bounded reward scale exactly linearly. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable {I : Type} [Fintype I] [Fintype K] {w : K → ℝ} {f : Multiset K → ℝ}

def copies (I : Type) (w : K → ℝ) (z : I × K) := w z.2
def together (I : Type) [Fintype I] (f : Multiset K → ℝ) (x : Multiset (I × K)) :=
  ∑ i, f (x.filterMap (bin i))

omit [Fintype K] in
theorem copies_nn (I : Type) (wn : 0 ≤ w) : 0 ≤ copies I w := fun z => wn z.2

theorem copies_mass (I : Type) [Fintype I] (w : K → ℝ) :
    size (copies I w) = Fintype.card I * size w := by
  simp [copies,size,Fintype.sum_prod_type]

omit [Fintype K] in
theorem together_bdd (I : Type) [Fintype I] (hf : Bdd f) : Bdd (together I f) :=
  Bdd.sum_fin univ (fun _ _ => hf.comp _)

theorem bin_split (wn : 0 ≤ w) (i : I) :
    ∃ a b : I × K → ℝ, copies I w = a+b ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Embedded a w (Prod.mk i) ∧ (∀ z, b z ≠ 0 → bin i z = none) := by
  refine ⟨fun z => if z.1 = i then w z.2 else 0,
    fun z => if z.1 = i then 0 else w z.2,?_,?_,?_,?_,?_⟩
  · funext z; simp [copies]; split <;> simp
  · intro j; change 0 ≤ if j.1 = i then w j.2 else 0; split <;> first | exact wn _ | exact le_rfl
  · intro j; change 0 ≤ if j.1 = i then 0 else w j.2; split <;> first | exact wn _ | exact le_rfl
  · intro g
    rw [Fintype.sum_prod_type]
    simp [ite_mul]
  · intro z hz
    by_cases h : z.1 = i
    · simp [h] at hz
    exact if_neg h

theorem bin_mean (wn : 0 ≤ w) (hf : Bdd f) (i : I) :
    avg (copies I w) (fun x => f (x.filterMap (bin i))) = avg w f := by
  obtain ⟨a,b,u,an,bn,e,v⟩ := bin_split wn i
  rw [u]
  exact part_mean an bn e (bin i) (fun k => by simp [bin]) v hf

theorem bin_cross (wn : 0 ≤ w) (hf : Bdd f) (p : avg w f = 0)
    (i j : I) (h : i ≠ j) :
    avg (copies I w) (fun x => f (x.filterMap (bin i)) * f (x.filterMap (bin j))) = 0 := by
  obtain ⟨a,b,u,an,bn,e,v⟩ := bin_split wn i
  have inv (x : Multiset K) (y : Multiset (I × K)) :
      f ((x.map (Prod.mk i) + y).filterMap (bin j)) = f (y.filterMap (bin j)) := by
    rw [Multiset.filterMap_add,Multiset.filterMap_map]
    have z : x.filterMap (bin j ∘ Prod.mk i) = 0 := by
      induction x using Multiset.induction_on with
      | empty => rfl
      | cons k x ih => rw [Multiset.filterMap_cons_none k x (show (bin j ∘ Prod.mk i) k = none from if_neg h),ih]
    rw [z,zero_add]
  rw [u,part_product an bn e (bin i) (fun k => by simp [bin]) v hf
    (hf.comp (fun z : Multiset (I × K) => z.filterMap (bin j))) inv,p,zero_mul]

theorem together_mean (I : Type) [Fintype I] (wn : 0 ≤ w) (hf : Bdd f) :
    avg (copies I w) (together I f) = Fintype.card I * avg w f := by
  have h := avg_sum (copies_nn I wn) univ
    (fun i (x : Multiset (I × K)) => f (x.filterMap (bin i))) (fun _ _ => hf.comp _)
  simp only [bin_mean wn hf,sum_const,card_univ,nsmul_eq_mul] at h
  exact h

theorem together_second (I : Type) [Fintype I] (wn : 0 ≤ w) (hf : Bdd f) (p : avg w f = 0) :
    avg (copies I w) (fun x => (together I f x)^2) =
      Fintype.card I * avg w (fun x => (f x)^2) := by
  let G := fun i (x : Multiset (I × K)) => f (x.filterMap (bin i))
  have b (i : I) : Bdd (G i) := hf.comp _
  have e (i : I) : avg (copies I w) (fun x => G i x * together I f x) =
      avg w (fun x => (f x)^2) := by
    simp only [together,mul_sum]
    rw [avg_sum (copies_nn I wn) univ (fun j x => G i x * G j x) (fun j _ => (b i).mul (b j))]
    rw [sum_eq_single i]
    · simpa only [G,sq] using bin_mean wn (hf.mul hf) i
    · exact fun j _ h => bin_cross wn hf p i j (Ne.symm h)
    simp
  have g : (fun x => (together I f x)^2) =
      (fun x => ∑ i, G i x * together I f x) := by
    funext x; rw [sq,← sum_mul]; rfl
  rw [g,avg_sum (copies_nn I wn) univ (fun i x => G i x * together I f x)
    (fun i _ => (b i).mul (together_bdd I hf))]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]

def variance (w : K → ℝ) (f : Multiset K → ℝ) :=
  avg w (fun x => (f x - avg w f)^2)

theorem together_var (I : Type) [Fintype I] (wn : 0 ≤ w) (hf : Bdd f) :
    variance (copies I w) (together I f) = Fintype.card I * variance w f := by
  have h := together_second I wn (hf.sub (bdd_const (avg w f)))
    (by rw [avg_sub wn hf (bdd_const _),avg_const,sub_self])
  simp only [together,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  rw [variance,together_mean I wn hf]
  exact h

#print axioms together_var
end
end Aloha.Access
