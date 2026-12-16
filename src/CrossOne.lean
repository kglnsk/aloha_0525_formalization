import CrossEmpty

/-! A one-point insertion is payable only against two missed
groups of pending points. This excludes every positive assignment
from the empty background, including the reversed one. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


def missingTwo (D : Tape K) (t : ℕ) (z : Multiset K) (k : K) :=
  D.covered t z ∧ (D.missed t z k).card = 2 ∧ ∀ d ∈ D.missed t z k, D.pending t d

theorem ready.missing (u : D.ready t (k ::ₘ z)) (a : k ∈ D.ask t) :
    D.missingTwo t z k := by
  obtain ⟨c,_,n,g⟩ := u
  rw [groups_add a] at n g
  exact ⟨(covered_add a).mp c,n,g⟩

theorem single_missing (a : l ∈ D.ask t) (u : D.crossSingle t w n k (l ::ₘ z) ≠ 0) :
    D.missingTwo t z l := (single_support u).1.missing a

theorem single_excludes (h : Poisson.count (D.ask t) z = 0)
    (a : l ∈ D.ask t) (u : D.crossSingle t w n k (l ::ₘ z) ≠ 0) :
    D.crossPair t w n k l z = 0 := by
  rw [crossPair_swap]
  by_contra v
  have g := empty_few h v
  rw [(single_missing a u).2.1] at g
  omega

theorem pair_only (h : Poisson.count (D.ask t) z = 0) (v : D.crossPair t w n k l z ≠ 0) :
    D.crossBill t w n (k ::ₘ l ::ₘ z) = 2*D.crossPair t w n k l z := by
  obtain ⟨_,i,j,_⟩ := pair_support v
  have l0 : D.crossSingle t w n k (l ::ₘ z) = 0 := by_contra fun a => v (single_excludes h j a)
  have k0 : D.crossSingle t w n l (k ::ₘ z) = 0 := by
    by_contra a
    apply v
    rw [crossPair_swap]
    exact single_excludes h i a
  rw [pair_cross h,l0,k0,add_zero,add_zero]

theorem single_amount (b : Basic n) (u : D.crossSingle t w n k x ≠ 0) :
    D.crossSingle t w n k x = len w (D.ask t)*n.G1/2 := by
  obtain ⟨p,h,_⟩ := single_support u
  obtain ⟨⟨d,e⟩,_,m⟩ := p.order
  rw [crossSingle_eq p m,Bridge.single] at u ⊢
  split
  · have s : 0 ≤ n.G1/2 := div_nonneg b.G1_nn (by norm_num)
    simp only [Bridge.chi,bridge,oneOther,h,decide_true,if_true,max_eq_left s]
    ring
  next v => exact False.elim (u (if_neg v))

theorem single_le (wn : 0 ≤ w) (b : Basic n) (D : Tape K) (t : ℕ) (k : K) (x : Multiset K) :
    D.crossSingle t w n k x ≤ len w (D.ask t)*n.G1/2 := by
  by_cases h : D.crossSingle t w n k x = 0
  · rw [h]
    exact div_nonneg (mul_nonneg (len_nn wn _) b.G1_nn) (by norm_num)
  exact (single_amount b h).le

theorem Catalog.single_zero (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0)
    (a : l ∈ D.ask t) (q : l ∈ (W.window z).E) :
    D.crossSingle t w n k (l ::ₘ z) = 0 := by
  by_contra v
  obtain ⟨c,g,_⟩ := single_missing a v
  rw [(p.no_miss h c a).mp q,card_empty] at g
  omega

#print axioms single_excludes
#print axioms pair_only
#print axioms single_le

end
end Aloha.Tape
