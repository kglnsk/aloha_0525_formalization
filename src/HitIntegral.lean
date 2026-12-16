import HitSlices

/-! The series in I₀ is integrated on all non-singleton levels.
Only singletons and ordered pairs leave position-dependent terms. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h : ℝ} {n : Profile}
  {f : Multiset K → ℝ} {E : Finset K}

def HitTail (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) (a h : ℝ) : Prop :=
  ∀ x, lives w x → meets E x → 3 ≤ x.card → f x ≤ -hn a h x.card

theorem hit_rest (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (p : Prices a h n) (bf : Bdd f) (t : HitTail w E f a h) :
    rest w (hit E f) ≤ vol w 2 (hit E fun x => f x+h) - b*∑' k, essentialTerm a h ((a-b)/a) k := by
  have bn : 0 ≤ b := (len_nn wn E).trans l.le
  have ba : b ≤ a := l.ge.trans ((len_size wn E).trans eq.le)
  have s := essential_summable ap.le p (div_nonneg (sub_nonneg.mpr ba) ap.le)
    ((div_le_iff₀ ap).mpr (by linarith))
  have d := hit_bdd E bf
  have tail : ∑' k, vol w (k+3) (hit E f) ≤ -b*∑' k, essentialTerm a h ((a-b)/a) (k+1) := by
    rw [← tsum_mul_left]
    apply tail_le wn d (((summable_nat_add_iff 1).mpr s).mul_left (-b))
    intro k
    rw [neg_mul,hit_essential ap]
    apply (vol_mono (g:=fun x => -hn a h (k+3)*ind (meets E) x) wn ?_).trans_eq
    · rw [vol_mul,hit_volume,eq,l,neg_mul]
    intro x hx c
    by_cases q : meets E x
    · simpa only [hit,ind,if_pos q,one_mul,mul_one,c] using t x hx q (by omega)
    simp [hit,ind,q]
  have low : vol w 2 (hit E fun x => f x+h) =
      vol w 2 (hit E f)+b*essentialTerm a h ((a-b)/a) 0 := by
    have e : (hit E fun x => f x+h) = fun x => hit E f x + h*ind (meets E) x := by
      funext x
      simp only [hit]
      ring
    rw [e,vol_plus,vol_mul,hit_volume,eq,l,hit_essential ap]
    norm_num [hn]
  unfold rest
  rw [((summable_nat_add_iff 2).mpr (summable wn d)).tsum_eq_zero_add,low,s.tsum_eq_zero_add]
  change vol w 2 (hit E f) + (∑' k, vol w (k+3) (hit E f)) ≤ _
  linarith

def singleBase (a b h : ℝ) (n : Profile) := g1 a h n - omegaP*Normal.gain a (a-b)

def offset (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ)
    (a b h : ℝ) (n : Profile) (k : K) :=
  f {k} - singleBase a b h n + ∑ j ∈ Eᶜ, w j*(f (k ::ₘ {j})+h)

def withinPairs (w : K → ℝ) (E : Finset K) (f : Multiset K → ℝ) (h : ℝ) :=
  area w E E (fun k j => f (k ::ₘ {j})+h+beta)/2

theorem hit_integral (wn : 0 ≤ w) (ap : 0 < a) (eq : size w = a) (l : len w E = b)
    (p : Prices a h n) (bf : Bdd f) (t : HitTail w E f a h) :
    U w (hit E f) - birth b/2 ≤
      b*I0 a b h n + (∑ k ∈ E, w k*offset w E f a b h n k) + withinPairs w E f h := by
  have z : hit E f 0 = 0 := by simp [hit,ind,meets]
  have u := hit_rest wn ap eq l p bf t
  rw [hit_two] at u
  rw [pieces wn (hit_bdd E bf),z,zero_add,hit_one]
  have m : withinPairs w E f h = area w E E (fun k j => f (k ::ₘ {j})+h)/2 + b*b*beta/2 := by
    unfold withinPairs
    rw [area_add,area_const,l]
    ring
  have e : (∑ k ∈ E, w k*offset w E f a b h n k) =
      (∑ k ∈ E, w k*f {k}) - b*singleBase a b h n +
      area w E Eᶜ (fun k j => f (k ::ₘ {j})+h) := by
    simp only [offset,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← l,len,sum_mul,area]
  rw [e,m]
  unfold I0 singleBase
  linarith only [u,share b]

#print axioms hit_integral
end
end Aloha.Poisson
