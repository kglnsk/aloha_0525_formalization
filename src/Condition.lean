import FinitePolicy
import Tally

/-! Disintegration of a true prefix, not necessarily terminal.
A known success position means its atom in the common partition.
The points left in A are Poisson with precisely the old-collision
indicator. All identities are unnormalized and include null prefixes. -/
namespace Aloha.Reference.Word
open Finset Poisson Real
open scoped Classical
noncomputable section

variable {K J I : Type} (P : Word K J I)

def Locked (x : Multiset K) := P.Cleared x ∧ ∀ j, Poisson.count (P.success j) x = 1

def before (A : Finset K) (x : Multiset K) := x.filter (· ∉ A)
def after (A : Finset K) (x : Multiset K) := x.filter (· ∈ A)
def hidden (A : Finset K) (f : Multiset K → Multiset K → ℝ) (x : Multiset K) :=
  f (before A x) (after A x)

theorem split_hidden (A : Finset K) (x : Multiset K) : before A x + after A x = x := by
  rw [add_comm]
  exact Multiset.filter_add_not _ _

theorem states {A : Finset K} (h : P.Fresh A) (y x : Multiset K) (d : Within A x) :
    P.TrueWord (y+x) ↔ P.Locked y ∧ P.Open (y+x) := by
  simp only [TrueWord,Locked,Cleared,count_add,count_disjoint d h.1,
    fun j => count_disjoint d (h.2 j),add_zero,and_assoc]

variable [Fintype K] {w : K → ℝ} {A : Finset K} {P : Word K J I}
theorem old_split (wn : 0 ≤ w) (h : P.Fresh A) (f : Multiset K → ℝ) (b : Bdd f) :
    P.integral w f = exp (-size w)*U (outside w (· ∈ A)) (fun y =>
      ind P.Locked y*U (part w A) (fun x => ind P.Open (y+x)*f (y+x))) := by
  rw [integral,slice wn A ((Bdd.indicator _).mul b)]
  refine congrArg (exp (-size w) * ·) (U_congr (outside_nn wn _) fun y _ => ?_)
  rw [← U_mul]
  apply U_congr (part_nn wn _)
  intro x u
  rw [ind,states _ h _ _ (part_mem u)]
  unfold ind
  split_ifs <;> first | ring1 | exfalso; tauto

omit [Fintype K] in
theorem projections {y x : Multiset K} (oy : lives (outside w (· ∈ A)) y)
    (ix : lives (part w A) x) :
    before A (y+x) = y ∧ after A (y+x) = x := by
  have a : ∀ k ∈ y, k ∉ A := fun k h t => oy k h (if_pos t)
  have b := part_mem ix
  unfold before after
  rw [Multiset.filter_add,Multiset.filter_add,Multiset.filter_eq_self.mpr a,
      Multiset.filter_eq_nil.mpr (fun k h => not_not.mpr (b k h)),
      Multiset.filter_eq_nil.mpr a,Multiset.filter_eq_self.mpr b,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

theorem compare (wn : 0 ≤ w) (h : P.Fresh A)
    {f g : Multiset K → Multiset K → ℝ} (bf : Bdd (hidden A f)) (bg : Bdd (hidden A g))
    (q : ∀ y, lives (outside w (· ∈ A)) y → P.Locked y →
      U (part w A) (fun x => ind P.Open (y+x)*f y x) ≤
      U (part w A) (fun x => ind P.Open (y+x)*g y x)) :
    P.integral w (hidden A f) ≤ P.integral w (hidden A g) := by
  rw [old_split wn h _ bf,old_split wn h _ bg]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have z {F : Multiset K → ℝ} (b : Bdd F) :=
    (Bdd.indicator P.Locked).mul (bdd_split (part_nn wn A) ((Bdd.indicator P.Open).mul b))
  apply U_mono (outside_nn wn _) (z bf) (z bg)
  intro y oy
  by_cases r : P.Locked y
  · rw [ind,if_pos r,one_mul,one_mul]
    have eq (D : Multiset K → Multiset K → ℝ) :
        U (part w A) (fun x => ind P.Open (y+x)*hidden A D (y+x)) =
        U (part w A) (fun x => ind P.Open (y+x)*D y x) := by
      exact U_congr (part_nn wn _) fun x v => by
        rw [hidden,(projections oy v).1,(projections oy v).2]
    rw [eq,eq]
    exact q y oy r
  simp [ind,r]

structure Listing (I : Type) where
  last : ℕ
  index : ℕ → I
  covers : ∀ i, ∃ j ≤ last, index j = i
  unique : ∀ j ≤ last, ∀ k ≤ last, index j = index k → j = k

def log (P : Word K J I) (q : Listing I) (y : Multiset K) : Geometry.Log K where
  last := q.last
  old := fun j => P.collisions (q.index j)
  known := fun j => Poisson.count (P.collisions (q.index j)) y

omit [Fintype K] in
theorem log_holds (P : Word K J I) (q : Listing I) (y x : Multiset K) :
    P.Open (y+x) ↔ (P.log q y).holds x := by
  simp only [Open,count_add,Geometry.Log.holds,Geometry.Log.background,log]
  refine ⟨fun h j _ => h (q.index j),fun h i => ?_⟩
  obtain ⟨j,l,rfl⟩ := q.covers i
  exact h j l

#print axioms old_split
#print axioms compare
end
end Aloha.Reference.Word
