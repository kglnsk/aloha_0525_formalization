import PullScript
import CountMoments

/-! Conditional iid sampling on a finite alphabet. The identity
draw_mark permits the selected set to depend on the entire unmarked
configuration. It cannot depend on the unused marks. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable [Fintype L]

def draw (q : L → ℝ) : ℕ → (Multiset L → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ i, q i * draw q n (fun x => f (i ::ₘ x))

variable {q : L → ℝ} {a b : Multiset L → ℝ}

theorem draw_vol (q : L → ℝ) (n : ℕ) (f : Multiset L → ℝ) :
    vol q n f = draw q n f / n.factorial := by
  induction n generalizing f with
  | zero => simp [vol,draw]
  | succ n ih =>
    rw [vol,draw]
    simp_rw [ih,← mul_div_assoc,← sum_div,div_div,Nat.factorial_succ]
    push_cast
    rw [mul_comm _ ((n:ℝ)+1)]

theorem draw_const (qt : size q = 1) (n : ℕ) (c : ℝ) :
    draw q n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draw]; simp_rw [ih,← sum_mul,show (∑ j, q j) = 1 from qt,one_mul]

theorem draw_add (q : L → ℝ) (n : ℕ) (f g : Multiset L → ℝ) :
    draw q n (fun x => f x + g x) = draw q n f + draw q n g := by
  have e := vol_plus q n f g
  simp only [draw_vol,← add_div] at e
  exact (div_left_inj' (by positivity : (n.factorial:ℝ) ≠ 0)).mp e

theorem draw_sum (q : L → ℝ) (n : ℕ) {I : Type} (s : Finset I) (f : I → Multiset L → ℝ) :
    draw q n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, draw q n (f i) := by
  have e := vol_sum q n s f
  simp only [draw_vol,← sum_div] at e
  exact (div_left_inj' (by positivity : (n.factorial:ℝ) ≠ 0)).mp e

theorem draw_mul (q : L → ℝ) (n : ℕ) (c : ℝ) (f : Multiset L → ℝ) :
    draw q n (fun x => c * f x) = c * draw q n f := by
  have e := vol_mul q n c f
  simp only [draw_vol,← mul_div_assoc] at e
  exact (div_left_inj' (by positivity : (n.factorial:ℝ) ≠ 0)).mp e

theorem draw_mono (qn : 0 ≤ q) {n : ℕ} (h : ∀ x, x.card = n → a x ≤ b x) :
    draw q n a ≤ draw q n b := by
  have t := vol_mono qn (fun x _ => h x)
  rw [draw_vol,draw_vol] at t
  exact (div_le_div_iff_of_pos_right (by positivity : (n.factorial:ℝ) > 0)).mp t

theorem draw_congr (qn : 0 ≤ q) {n : ℕ} (h : ∀ x, x.card = n → a x = b x) :
    draw q n a = draw q n b := by
  exact le_antisymm (draw_mono qn (fun x hx => (h x hx).le))
    (draw_mono qn (fun x hx => (h x hx).ge))

theorem draw_bound (qn : 0 ≤ q) (qt : size q = 1) {B : ℝ} (h : ∀ x, |a x| ≤ B)
    (n : ℕ) : |draw q n a| ≤ B := by
  have l := draw_mono (n := n) (a := fun _ => -B) qn (fun x _ => (abs_le.mp (h x)).1)
  have r := draw_mono (n := n) (b := fun _ => B) qn (fun x _ => (abs_le.mp (h x)).2)
  rw [draw_const qt] at l r
  exact abs_le.mpr ⟨l,r⟩

def marked (w : K → ℝ) (q : L → ℝ) := fun z : K × L => w z.1 * q z.2
variable [Fintype K] {w : K → ℝ}

omit [Fintype L] [Fintype K] in
theorem marked_nn (wn : 0 ≤ w) (qn : 0 ≤ q) : 0 ≤ marked w q :=
  fun _ => mul_nonneg (wn _) (qn _)

theorem marked_mass (w : K → ℝ) (qt : size q = 1) : size (marked w q) = size w := by
  simp only [size,marked,Fintype.sum_prod_type,← mul_sum,show (∑ j, q j) = 1 from qt,mul_one]

/-- Retain only marks on the selected packets. -/
def retained (R : Multiset K → Set K) (z : Multiset (K × L)) :=
  (takeSet (Prod.fst ⁻¹' R (z.map Prod.fst)) z).map Prod.snd

theorem draw_mark (w : K → ℝ) (qt : size q = 1) (n : ℕ) (R : Multiset K → Set K)
    (f : Multiset K → Multiset L → ℝ) :
    draw (marked w q) n (fun z => f (z.map Prod.fst) (retained R z)) =
      draw w n (fun x => draw q (takeSet (R x) x).card (f x)) := by
  induction n generalizing R f with
  | zero => simp [draw,takeSet,retained]
  | succ n ih =>
    let F (i : K) (j : L) (x : Multiset K) (y : Multiset L) :=
      f (i ::ₘ x) (if i ∈ R (i ::ₘ x) then j ::ₘ y else y)
    have h (i : K) (j : L) (z : Multiset (K × L)) :
        f (((i,j) ::ₘ z).map Prod.fst) (retained R ((i,j) ::ₘ z)) =
        F i j (z.map Prod.fst) (retained (fun x => R (i ::ₘ x)) z) := by
      by_cases p : i ∈ R (i ::ₘ z.map Prod.fst) <;>
        simp [retained,F,take_cons,p]
    rw [draw,draw,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [marked,h,ih,mul_assoc,← mul_sum]
    congr 1
    simp_rw [← draw_mul,← draw_sum]
    congr 1
    funext x
    by_cases p : i ∈ R (i ::ₘ x)
    · simp [F,take_cons,p,draw,draw_sum,draw_mul]
    · simp only [F,p,if_false,take_cons,← sum_mul,show (∑ j, q j) = 1 from qt,one_mul]

#print axioms draw_mark
end
end Aloha.Access
