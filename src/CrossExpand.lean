import Catalog

/-! Expand the insertion payments on an actual pair and on an actual
triple. Coincident atoms still represent distinct occurrences. -/
namespace Aloha.Poisson
open Geometry Finset
open scoped Classical
noncomputable section

variable {K : Type} {S : Finset K} {y : Multiset K}

theorem pick_inside {f : K → Multiset K → ℝ} (h : count S y = 0)
    (s : ∀ i z, f i z ≠ 0 → i ∈ S) (x : Multiset K) :
    pick f (y+x) = pick (fun k z => f k (y+z)) x := by
  induction x using Multiset.induction_on generalizing f with
  | empty =>
    rw [add_zero,pick_zero,← pick_nil y]
    exact pick_congr fun k m => by_contra fun n => Tape.no_hit h m (s _ _ n)
  | cons k z ih =>
    rw [Multiset.add_cons,pick_cons,pick_cons,ih (f:=fun i a => f i (k ::ₘ a))
      (fun i a => s i (k ::ₘ a))]
    simp only [Multiset.add_cons]

theorem pairs_inside {f : K → K → Multiset K → ℝ} (h : count S y = 0)
    (s : ∀ i j z, f i j z ≠ 0 → i ∈ S ∧ j ∈ S) (x : Multiset K) :
    pairs f (y+x) = pairs (fun k l z => f k l (y+z)) x := by
  rw [pairs,pairs,pick_inside h]
  · exact pick_congr fun k _ => pick_inside h (fun j z n => (s k j z n).2) _
  intro i z n
  obtain ⟨j,_,r⟩ := pick_supported n
  exact (s i j _ r).1

theorem pairs_three (f : K → K → Multiset K → ℝ) (k l j : K) :
    pairs f (k ::ₘ l ::ₘ {j}) = (f k l {j} + f l k {j}) +
      (f k j {l} + f j k {l}) + (f l j {k} + f j l {k}) := by
  change pairs f (k ::ₘ l ::ₘ j ::ₘ 0) = _
  simp only [pairs,pick_cons,pick_zero]
  simp only [Multiset.cons_zero]
  ring

end
end Aloha.Poisson
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {j : K}

theorem crossPair_swap (D : Tape K) (t : ℕ) (w : K → ℝ) (n : Profile) (k l : K)
    (z : Multiset K) : D.crossPair t w n k l z = D.crossPair t w n l k z := by
  simp only [crossPair,Bridge.target,Bridge.rect,onRect]
  simp only [and_comm (a:=k ∈ _),add_comm]

theorem pair_cross (h : Poisson.count (D.ask t) z = 0) (k l : K) (w : K → ℝ) (n : Profile) :
    D.crossBill t w n (k ::ₘ l ::ₘ z) =
      2 * D.crossPair t w n k l z +
      (D.crossSingle t w n k (l ::ₘ z) + D.crossSingle t w n l (k ::ₘ z)) := by
  rw [show k ::ₘ l ::ₘ z = z + (k ::ₘ {l}) by
      change _ = z + (k ::ₘ l ::ₘ 0); simp only [Multiset.add_cons,add_zero],
    crossBill,pairs_inside h (fun _ _ _ a =>
      ⟨(pair_support a).2.1,(pair_support a).2.2.1⟩),pairs_two,
    pick_inside h (fun _ _ a => (single_support a).2.2.1)]
  simp only [show ({l} : Multiset K) = l ::ₘ 0 from rfl,pick_cons,pick_zero,add_zero,
    Multiset.add_cons]
  rw [crossPair_swap D t w n k l,two_mul]

theorem single_off (u : Poisson.count (D.ask t) x ≠ 2) :
    pick (D.crossSingle t w n) x = 0 := by
  by_contra e
  obtain ⟨k,m,g⟩ := pick_supported e
  obtain ⟨_,l,h,_⟩ := single_support g
  apply u
  rw [← Multiset.cons_erase m,count_one,l,if_pos h]

theorem triple_cross (h : Poisson.count (D.ask t) z = 0)
    (a : k ∈ D.ask t) (b : l ∈ D.ask t) (c : j ∈ D.ask t) (w : K → ℝ) (n : Profile) :
    D.crossBill t w n (k ::ₘ l ::ₘ j ::ₘ z) =
      2*D.crossPair t w n k l (j ::ₘ z) +
      2*D.crossPair t w n k j (l ::ₘ z) + 2*D.crossPair t w n l j (k ::ₘ z) := by
  have v : Poisson.count (D.ask t) (k ::ₘ l ::ₘ j ::ₘ z) ≠ 2 := by
    simp [count_one,h,a,b,c]
  rw [crossBill,single_off v,add_zero,
    show k ::ₘ l ::ₘ j ::ₘ z = z + (k ::ₘ l ::ₘ {j}) by
      change _ = z + (k ::ₘ l ::ₘ j ::ₘ 0); simp only [Multiset.add_cons,add_zero],
    pairs_inside h (fun _ _ _ a => ⟨(pair_support a).2.1,(pair_support a).2.2.1⟩),
    pairs_three]
  simp only [show ∀ m : K, ({m} : Multiset K) = m ::ₘ 0 from fun _ => rfl,
    Multiset.add_cons,add_zero]
  rw [crossPair_swap D t w n k l,crossPair_swap D t w n k j,crossPair_swap D t w n l j]
  ring

theorem cross_off (u : Poisson.count (D.ask t) x ≠ 2) (v : Poisson.count (D.ask t) x ≠ 3) :
    D.crossBill t w n x = 0 := by
  rw [crossBill,single_off u,add_zero,← pairs_nil x]
  apply pairs_congr
  intro k l z e
  by_contra h
  obtain ⟨p,a,b,_⟩ := pair_support h
  have := p.2.1
  rw [← e,count_one,count_one,if_pos a,if_pos b] at u v
  omega

#print axioms pair_cross
#print axioms triple_cross
end
end Aloha.Tape
