import SurvivorRegion

/-! Exact pathwise accounting for survivors and ordered pairs together. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Shape

theorem rate_range {x : ℝ} (n : 0 ≤ x) : 0 ≤ survivorRate x ∧ survivorRate x ≤ solo := by
  refine ⟨div_nonneg (survivorNonneg _) n,?_⟩
  rcases n.eq_or_lt with e|h
  · rw [← e,survivorRate,div_zero]
    exact sp.le
  exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ rp.le) n) sp.le)

theorem rate_mono {x y : ℝ} (n : 0 ≤ x) (q : x ≤ y) : survivorRate x ≤ survivorRate y := by
  by_cases g : x ≤ rad
  · rw [survivorRate,survivor,max_eq_right (sub_nonpos.mpr g),mul_zero,zero_div]
    exact (rate_range (n.trans q)).1
  have p := rp.trans (lt_of_not_ge g)
  unfold survivorRate survivor
  rw [max_eq_left (by linarith : 0 ≤ x-rad),max_eq_left (by linarith : 0 ≤ y-rad)]
  apply (div_le_div_iff₀ p (p.trans_le q)).mpr
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg sp.le rp.le)]

end Shape
namespace Tape
variable {K J I : Type} [Fintype K] (D : Tape K) (t i : ℕ) (w : K → ℝ)

def soloValue (k l : K) (x : Multiset K) :=
  if D.alone t i k l x then survivorRate (len w (D.soloSet t i x)) else 0

def soloLoss (k l : K) (x : Multiset K) :=
  if D.alone t i k l x ∧ Poisson.count (D.ask t) x ≤ 1 then
    survivorRate (len w (D.soloSet t i x)) -
      (if l ∈ D.ask t then 0 else survivorRate (len w (D.soloSet t i x \ D.ask t)))
  else 0

def survivors (z : Multiset K) := ∑ i ∈ range t, pairs (D.soloValue t i w) z
def soloDebit (z : Multiset K) := ∑ i ∈ range t, pairs (D.soloLoss t i w) z
def assets (z : Multiset K) := D.capital t w z + D.survivors t w z

variable {D t i} {x : Multiset K} {k l : K} {W : Reference.Word K J I}

theorem solo_clear (u : i < t) (b : ¬ D.busy t) :
    D.soloSet (t+1) i x = D.soloSet t i x \ D.ask t := by
  rw [soloSet,soloSet,D.unchanged u (Or.inl b),D.next_clear b]
  ext
  simp [and_assoc]

theorem solo_t (D : Tape K) (t i : ℕ) (x : Multiset K) :
    (D.rect t i x).t (part w (D.U t)) (D.ask t) = len w (D.soloSet t i x \ D.ask t) := by
  rw [Box.t,len_part,soloSet]
  congr 1
  ext
  simp only [mem_sdiff,mem_inter]
  tauto

theorem solo_balance (u : i < t) (c : D.Clean (t+1))
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) :
    D.soloValue t i w k l x + D.starts t i w k l x =
      D.soloValue (t+1) i w k l x + D.soloLoss t i w k l x := by
  have q := (Matches.succ.mp m).2
  rw [count_one,count_one] at q
  by_cases h : D.pending t k
  · have no : ¬D.alone t i k l x := fun p => p.1.2.2 h
    by_cases v : D.creates t i k l x
    · have ⟨_,_,a,b,e⟩ := v
      have n : ¬ D.busy t := by rw [q,if_pos a,if_neg b,e]; decide
      simp only [soloValue,starts,soloLoss,no,creates_new u m h,v,false_and,↓reduceIte,
        D.solo_t w,solo_clear u n,zero_add,add_zero]
    simp [soloValue,starts,soloLoss,no,creates_new u m h,v]
  have no : ¬D.creates t i k l x := fun p => h p.1.1
  rw [starts,if_neg no,add_zero,soloValue,soloValue,soloLoss,alone_old u m c h]
  by_cases v : D.alone t i k l x
  · have a := v.absent c
    rw [if_neg a] at q
    by_cases e : Poisson.count (D.ask t) x ≤ 1
    · by_cases b : l ∈ D.ask t
      · simp [v,b,e,show ¬2 ≤ Poisson.count (D.ask t) x by omega]
      have n : ¬ D.busy t := by rw [q,if_neg b]; omega
      simp [v,e,b,solo_clear u n]
    have g : 2 ≤ Poisson.count (D.ask t) x := by omega
    have r : D.busy t := q.mpr (by omega)
    simp [v,e,g,soloSet,D.next_busy r,D.unchanged u (.inr g)]
  simp [v]

theorem solo_total (c : D.Clean (t+1)) (m : D.Matches (t+1) x) :
    D.survivors t w x + D.started t w x = D.survivors (t+1) w x + D.soloDebit t w x := by
  have n : pairs (D.soloValue (t+1) t w) x = 0 := by
    rw [← pairs_nil x]
    exact pairs_congr fun _ _ _ _ => if_neg (alone_new c)
  rw [survivors,survivors,started,soloDebit,sum_range_succ,n,add_zero,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  rw [← pairs_add,← pairs_add]
  apply pairs_congr
  rintro k l y rfl
  exact solo_balance w (mem_range.mp h) c m

theorem Represents.asset_balance (p : D.Represents t W)
    (c : D.Clean (t+1)) (m : D.Matches (t+1) x) :
    D.assets t w x - D.assets (t+1) w x =
      D.debit t w x + D.soloDebit t w x - W.newPairs w (D.ask t) x := by
  unfold assets
  linarith only [p.pair_balance w c m,solo_total w c m]

@[simp] theorem assets_zero (D : Tape K) (x : Multiset K) : D.assets 0 w x = 0 := by
  simp [assets,survivors]

#print axioms Represents.asset_balance
end Tape
end
end Aloha
