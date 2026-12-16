import ChoiceBits

/-! A failed single substitution and the absence of an unrevealed
competitor certify one forced bit. The two-point restriction needed
for the price of long queries follows from the same observation. -/
namespace Aloha.Bits
open Finset
open scoped Classical
noncomputable section

variable {ι J : Type} [Fintype ι]
def flipAt (x : Labels ι) (i : ι) : Labels ι := Function.update x i (!x i)
def hits (B : ι → Bool → Prop) (x : Labels ι) : Finset ι := univ.filter (fun k => B k (x k))
def feasible (queries : J → ι → Bool → Prop) : Finset (Labels ι) :=
  univ.filter (fun x => ∀ j, 2 ≤ (hits (queries j) x).card)

variable {B : ι → Bool → Prop} {x : Labels ι} {i : ι}
variable {Q : J → ι → Bool → Prop} {t : ι → ℝ}

@[simp] theorem hits_iff {k : ι} : k ∈ hits B x ↔ B k (x k) := by simp [hits]
@[simp] theorem feasible_iff : x ∈ feasible Q ↔ ∀ j, 2 ≤ (hits (Q j) x).card := by simp [feasible]

theorem violation (hx : 2 ≤ (hits B x).card) (h : (hits B (flipAt x i)).card < 2) :
    (hits B x).card = 2 ∧ i ∈ hits B x ∧ ¬ B i (!x i) := by
  have sub : (hits B x).erase i ⊆ hits B (flipAt x i) := by
    intro k hk
    obtain ⟨ne,g⟩ := mem_erase.mp hk
    rw [hits_iff, flipAt,Function.update_of_ne ne]
    exact hits_iff.mp g
  have m := card_le_card sub
  have u : i ∈ hits B x := by
    by_contra v
    rw [erase_eq_of_notMem v] at m
    omega
  rw [card_erase_of_mem u] at m
  refine ⟨by omega,u,?_⟩
  intro b
  have s : hits B x ⊆ hits B (flipAt x i) := by
    intro k hk
    by_cases q : k = i
    · simpa [q, flipAt] using b
    exact sub (mem_erase.mpr ⟨q,hk⟩)
  exact (not_le.mpr h) (hx.trans (card_le_card s))

theorem forced (j : J) (h : (hits (Q j) (flipAt x i)).card < 2)
    (stop : ∀ k, k ≠ i → t k ≤ t i → ¬ Q j k (x k) → ¬ Q j k (!x k)) :
    Forced (feasible Q) t x i := by
  intro y hy earlier
  by_contra ne
  have f : y i = (!x i) := by cases b : x i <;> cases a : y i <;> simp_all only [Bool.not_true,
    Bool.not_false,ne_eq,not_true_eq_false]
  have sub : hits (Q j) y ⊆ hits (Q j) (flipAt x i) := by
    intro k hk
    rw [hits_iff] at hk ⊢
    by_cases u : k = i
    · simpa [u,f,flipAt] using hk
    rw [flipAt, Function.update_of_ne u]
    rcases lt_or_ge (t i) (t k) with l|l
    · rwa [earlier k l] at hk
    by_contra m
    have d := stop k u l m
    cases b : x k <;> cases a : y k <;> simp_all
  exact (not_le.mpr h) ((feasible_iff.mp hy j).trans (card_le_card sub))

theorem witness {x : Labels ι} (h : flipAt x i ∉ feasible Q) :
    ∃ j, (hits (Q j) (flipAt x i)).card < 2 := by
  simpa [feasible_iff,not_forall] using h

/-- Even when several different violations are possible, fixing the one
selected by each substitute cannot give more than two charges per query. -/
theorem multiplicity (hx : x ∈ feasible Q) (select : ι → Option J)
    (valid : ∀ i j, select i = some j → (hits (Q j) (flipAt x i)).card < 2) (j : J) :
    (univ.filter (fun i => select i = some j)).card ≤ 2 := by
  let S := univ.filter (fun i => select i = some j)
  rcases S.eq_empty_or_nonempty with emp|⟨k,hk⟩
  · rw [show univ.filter (fun i => select i = some j) = ∅ from emp,card_empty]
    decide
  have v (i : ι) (hi : i ∈ S) :=
    violation (feasible_iff.mp hx j) (valid i j (mem_filter.mp hi).2)
  exact (card_le_card (show S ⊆ hits (Q j) x from fun i hi => (v i hi).2.1)).trans_eq (v k hk).1

#print axioms forced
#print axioms multiplicity
end
end Aloha.Bits
