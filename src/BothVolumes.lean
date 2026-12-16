import HitBounds

/-! Volumes for disjoint classes D and R in the complement of E.
All areas below are computed in the original measure, with atoms
of arbitrary mass. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar TwoClasses
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h d r p c : ℝ} {n : Profile}
  {f : Multiset K → ℝ} {E D R : Finset K}

def both (D R : Finset K) (x : Multiset K) := meets D x ∧ meets R x

omit [Fintype K] in
theorem meets_union (D R : Finset K) (x : Multiset K) :
    meets (D ∪ R) x ↔ meets D x ∨ meets R x := by
  simp [meets,and_or_left,exists_or]

omit [Fintype K] in
theorem len_union (w : K → ℝ) (q : Disjoint D R) :
    len w (D ∪ R) = len w D+len w R := sum_union q

theorem both_volume (w : K → ℝ) (q : Disjoint D R) (k : ℕ) :
    vol w k (ind (both D R)) = coeff (size w) k -
      coeff (size w-len w D) k - coeff (size w-len w R) k +
      coeff (size w-len w D-len w R) k := by
  have t : ind (both D R) = fun x => ind (meets D) x + ind (meets R) x -
      ind (meets (D ∪ R)) x := by
    funext x
    by_cases u : meets D x <;> by_cases v : meets R x <;>
      simp [ind,both,meets_union,u,v]
  rw [t,vol_minus,vol_plus,hit_volume,hit_volume,hit_volume,len_union w q,← sub_sub]
  ring

theorem levels_both (eq : size w = c) (u : len w D = p) (v : len w R = r)
    (q : Disjoint D R) :
    vol w 2 (ind (both D R)) = p*r ∧
    vol w 3 (ind (both D R)) = p*r*(p+r)/2 + p*r*(c-p-r) ∧
    vol w 4 (ind (both D R)) = V4 p r (c-p-r) ∧
    vol w 5 (ind (both D R)) = V5 p r (c-p-r) := by
  simp only [both_volume w q,eq,u,v,coeff,V4,V5]
  norm_num [Nat.factorial]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

omit [Fintype K] in
theorem len_part_of (w : K → ℝ) (u : D ⊆ E) : len (part w E) D = len w D :=
  sum_congr rfl fun _ hk => if_pos (u hk)

theorem len_out_of (w : K → ℝ) (u : D ⊆ Eᶜ) :
    len (outside w (· ∈ E)) D = len w D :=
  sum_congr rfl fun _ hk => if_neg (mem_compl.mp (u hk))

theorem restrict_within (w : K → ℝ) (E : Finset K) (n : ℕ) (f : Multiset K → ℝ) :
    vol w n (fun x => ind (Within E) x*f x) = vol (part w E) n f := by
  have h : Within E = avoids (· ∉ E) := by ext; simp [Within,avoids]
  rw [h,vol_avoids]
  congr 2
  funext k
  by_cases q : k ∈ E <;> simp [outside,part,q]

theorem triple_both (w : K → ℝ) (u : len w D = p) (v : len w R = r) (q : Disjoint D R) :
    vol w 3 (fun x => ind (Within (D ∪ R)) x*ind (both D R) x) = p*r*(p+r)/2 := by
  have s : size (part w (D ∪ R)) = p+r :=
    (part_size _ _).trans ((len_union w q).trans (congrArg₂ (·+·) u v))
  rw [restrict_within,(levels_both s ((len_part_of w subset_union_left).trans u)
    ((len_part_of w subset_union_right).trans v) q).2.1]
  ring

#print axioms levels_both
end
end Aloha.Poisson
