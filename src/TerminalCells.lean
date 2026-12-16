import ClockTotal

/-! A true terminal word. K indexes atoms inside a success cell j,
obtained by partitioning by the finitely many old collision queries.
Zero-length atoms and empty sets of query labels are allowed. -/
namespace Aloha.Info
open Finset Clock
open scoped Classical
noncomputable section

structure Cells (J I K : Type) [Fintype J] [Fintype K] where
  len : J → K → ℝ
  inside : I → J → K → Prop
  d : I → ℝ
  nn : ∀ j k, 0 ≤ len j k
  pos : ∀ j, 0 < ∑ k, len j k
  area : ∀ i, ∑ j, ∑ k with inside i j k, len j k ≤ d i

namespace Cells
variable {J I K : Type} [Fintype J] [Fintype K] (C : Cells J I K)
def a (j : J) := ∑ k, C.len j k
def overlap (i : I) (j : J) := ∑ k with C.inside i j k, C.len j k
def hits (x : J → K) (i : I) := univ.filter (fun j => C.inside i j (x j))
def Good (x : J → K) : Prop := ∀ i, 2 ≤ (C.hits x i).card
def Possible (x : J → K) (j : J) (k : K) := C.Good (Function.update x j k)
def b (x : J → K) (j : J) := ∑ k with C.Possible x j k, C.len j k

variable {C} {x : J → K} {i : I} {j : J} {k : K}

theorem an (C : Cells J I K) (j : J) : 0 < C.a j := C.pos j
theorem bn (C : Cells J I K) (x : J → K) (j : J) : 0 ≤ C.b x j :=
  sum_nonneg (fun k _ => C.nn j k)
theorem ba (C : Cells J I K) (x : J → K) (j : J) : C.b x j ≤ C.a j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => C.nn j k)
theorem overlap_nn (C : Cells J I K) (i : I) (j : J) : 0 ≤ C.overlap i j :=
  sum_nonneg (fun k _ => C.nn j k)
theorem overlap_le (C : Cells J I K) (i : I) (j : J) : C.overlap i j ≤ C.a j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => C.nn j k)
@[simp] theorem hit : j ∈ C.hits x i ↔ C.inside i j (x j) := by simp [hits]

theorem fails (h : ¬ C.Possible x j k) : ∃ i, (C.hits (Function.update x j k) i).card < 2 := by
  simpa [Possible,Good,not_forall] using h

/-- Only the chosen locations and this alternative enter the choice. -/
def choose (C : Cells J I K) (x : J → K) (j : J) (k : K) : Option I :=
  if h : C.Possible x j k then none else some (Classical.choose (fails h))

theorem chosen (e : C.choose x j k = some i) :
    (C.hits (Function.update x j k) i).card < 2 := by
  unfold choose at e
  split at e
  · contradiction
  · rename_i h
    cases e
    exact Classical.choose_spec (fails h)

theorem necessary (g : C.Good x) (e : C.choose x j k = some i) :
    (C.hits x i).card = 2 ∧ j ∈ C.hits x i ∧ ¬ C.inside i j k := by
  let B := fun (l : J) (b : Bool) => C.inside i l (if b then k else x l)
  have f : Bits.hits B (Bits.flipAt (fun _ => false) j) = C.hits (Function.update x j k) i := by
    ext l
    by_cases q : l = j <;> simp [B,Bits.flipAt,q]
  have z : Bits.hits B (fun _ => false) = C.hits x i := by ext; simp [B]
  have v := Bits.violation (x:=fun _ => false) (i:=j) (B:=B) (by rw [z]; exact g i)
    (by rw [f]; exact chosen e)
  rw [z] at v
  exact v

theorem mustHit (g : C.Good x) (e : C.choose x j k = some i) {l : K} (p : C.Possible x j l) :
    C.inside i j l := by
  obtain ⟨eq,hj,_⟩ := necessary g e
  by_contra v
  have sub : C.hits (Function.update x j l) i ⊆ (C.hits x i).erase j := by
    intro m hm
    rw [hit] at hm
    have ne : m ≠ j := by intro r; subst m; simp [v] at hm
    exact mem_erase.mpr ⟨ne,hit.mpr (by rwa [Function.update_of_ne ne] at hm)⟩
  have r := (p i).trans (card_le_card sub)
  rw [card_erase_of_mem hj,eq] at r
  omega

theorem widthIn (g : C.Good x) (e : C.choose x j k = some i) :
    C.b x j ≤ C.overlap i j :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_filter.mpr ⟨mem_univ _,mustHit g e (mem_filter.mp h).2⟩) (fun k _ _ => C.nn j k)

def q (C : Cells J I K) (x : J → K) (j : J) (i : I) :=
  ∑ k with C.choose x j k = some i, C.len j k

theorem choice_of_ne (h : C.q x j i ≠ 0) : ∃ k, C.choose x j k = some i := by
  by_contra! e
  exact h (by simp [q,e])

theorem split_length [Fintype I] (C : Cells J I K) (x : J → K) (j : J) :
    ∑ i, C.q x j i = C.a j-C.b x j := by
  have u := sum_fiberwise univ (C.choose x j) (C.len j)
  rw [Fintype.sum_option] at u
  have t : (univ.filter fun k => C.choose x j k = none) = univ.filter (C.Possible x j) := by
    ext k
    by_cases h : C.Possible x j k <;> simp [choose,h]
  rw [t] at u
  exact eq_sub_of_add_eq' u

theorem two (g : C.Good x) (i : I) : (univ.filter fun j => C.q x j i ≠ 0).card ≤ 2 := by
  let S := univ.filter fun j => C.q x j i ≠ 0
  rcases S.eq_empty_or_nonempty with emp|⟨j,h⟩
  · rw [show (univ.filter fun j => C.q x j i ≠ 0) = ∅ from emp,card_empty]
    decide
  obtain ⟨_,e⟩ := choice_of_ne (mem_filter.mp h).2
  have sub : S ⊆ C.hits x i := by
    intro l hl
    obtain ⟨_,e⟩ := choice_of_ne (mem_filter.mp hl).2
    exact (necessary g e).2.1
  exact (card_le_card sub).trans_eq (necessary g e).1

def race (C : Cells J I K) (x : J → K) (i : I) : Race J where
  cells := univ.filter (fun j => j ∉ C.hits x i)
  len := C.a
  portion := C.overlap i
  pos := fun j _ => C.an j
  nonneg := fun j _ => C.overlap_nn i j
  bound := fun j _ => C.overlap_le i j

theorem narrow (g : C.Good x) (h : C.q x j i ≠ 0) :
    (C.race x i).width ≤ C.d i-C.b x j := by
  obtain ⟨_,e⟩ := choice_of_ne h
  have a := (necessary g e).2.1
  have q : j ∉ (C.race x i).cells := by simp [race,hit.mp a]
  have u := sum_le_sum_of_subset_of_nonneg (subset_univ (insert j (C.race x i).cells))
    (f:=C.overlap i) (fun l _ _ => C.overlap_nn i l)
  rw [sum_insert q] at u
  have v := u.trans (C.area i)
  exact le_sub_iff_add_le'.mpr ((add_le_add_left (widthIn g e) _).trans v)

def plan [Fintype I] (C : Cells J I K) {x : J → K} (g : C.Good x) : Plan J I where
  a := C.a
  b := C.b x
  d := C.d
  q := C.q x
  race := fun _ i => C.race x i
  pos := C.an
  bn := C.bn x
  qn := fun j _ => sum_nonneg (fun k _ => C.nn j k)
  partition := C.split_length x
  atMostTwo := two g
  narrow := fun _ _ h => narrow g h

#print axioms narrow
#print axioms two
#print axioms plan
end Cells
end
end Aloha.Info
