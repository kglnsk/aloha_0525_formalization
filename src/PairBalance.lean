import BirthStep

/-! The local Mecke debit equals the change of total pair value,
less creation of survivors and plus the exact new-order price. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Shape Price
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] (D : Tape K) (t : ℕ) (w : K → ℝ)

def capital (z : Multiset K) := ∑ i ∈ range t, pairs (D.valueAt t i w) z
def started (z : Multiset K) := ∑ i ∈ range t, pairs (D.starts t i w) z

@[simp] theorem capital_zero (z : Multiset K) : D.capital 0 w z = 0 := by simp [capital]

variable {D t w} {W : Reference.Word K J I} {x : Multiset K} {i : ℕ} {k l : K}

theorem active.two (g : D.active t i k l x) : onlyTwo (D.ask i) k l x := by
  obtain ⟨_,_,_,a,b,e,_⟩ := (D.active_iff _ _ _ _ _).mp g
  rw [count_one,count_one,if_pos a,if_pos b] at e
  exact ⟨a,b,by omega⟩

theorem capital_range (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (z : Multiset K) :
    0 ≤ D.capital t w z ∧ D.capital t w z ≤ delta*t := by
  have b (i : ℕ) (k l : K) (x : Multiset K) :
      0 ≤ D.valueAt t i w k l x ∧ D.valueAt t i w k l x ≤ delta/2 := by
    unfold valueAt
    split
    · exact valueRange (len_nn (part_nn wn _) _)
        (len_le (part_nn wn _) (D.rect t i x).sub) (len_nn (part_nn wn _) _)
    exact ⟨le_rfl,half_pos dp |>.le⟩
  have g (i : ℕ) : |pairs (D.valueAt t i w) z| ≤ 2*(delta/2) := by
    apply pair_bound (D.ask i) (half_pos dp).le
    · intro k l x
      rw [abs_of_nonneg (b i k l x).1]
      exact (b i k l x).2
    exact fun k l x q => active.two (by by_contra v; exact q (if_neg v))
  constructor
  · exact sum_nonneg fun i _ =>
      pick_nn (fun k _ => pick_nn (fun l x => (b i k l x).1) _) _
  apply le_trans (sum_le_sum (s:=range t) (fun i _ => (abs_le.mp (g i)).2))
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem capital_bdd (D : Tape K) (t : ℕ) (wn : 0 ≤ w) : Bdd (D.capital t w) :=
  ⟨delta*t,mul_nonneg dp.le (Nat.cast_nonneg _),fun z => by
    rw [abs_of_nonneg (D.capital_range t wn z).1]
    exact (D.capital_range t wn z).2⟩

theorem Represents.finished (p : D.Represents t W) (u : W.Over w) {z : Multiset K}
    (l : lives w z) : D.capital t w z = 0 := by
  apply sum_eq_zero
  intro i _
  rw [← pairs_nil z]
  apply pairs_congr
  intro k j y e
  apply if_neg
  intro m
  have g := D.memU.mpr m.1
  have r : w k ≠ 0 := l k (e ▸ Multiset.mem_cons_self _ _)
  rcases u.1 k r with a|⟨d,a⟩
  · exact disjoint_left.mp p.region.1 g a
  exact disjoint_left.mp (p.region.2 d) g a

theorem one_balance (w : K → ℝ) (u : i < t) (c : D.Clean (t+1)) (m : D.Matches (t+1) x) :
    pairs (D.valueAt t i w) x =
      pairs (D.valueAt (t+1) i w) x + pairs (D.starts t i w) x + D.lossAt t w i x := by
  rw [loss_orders,← pairs_add,← pairs_add]
  apply pairs_congr
  rintro k l y rfl
  exact order_balance w u c m

theorem Represents.pair_balance (p : D.Represents t W) (w : K → ℝ)
    (c : D.Clean (t+1)) (m : D.Matches (t+1) x) :
    D.capital t w x - D.capital (t+1) w x =
      D.debit t w x - W.newPairs w (D.ask t) x + D.started t w x := by
  have a := sum_congr (s₁:=range t) rfl (fun i u => one_balance w (mem_range.mp u) c m)
  rw [sum_add_distrib,sum_add_distrib] at a
  unfold capital debit started
  rw [sum_range_succ,new_orders p c m]
  linarith only [a]

#print axioms Represents.pair_balance
end
end Aloha.Tape
