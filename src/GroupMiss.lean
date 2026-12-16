import CrossIntegral

/-! Exterior algebra. The groups of a one-point background are exactly
the groups missed by its unique interior point. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {j : ℕ}

omit [Fintype K] in
theorem no_hit {S : Finset K} (h : Poisson.count S z = 0) {k : K} (m : k ∈ z) :
    k ∉ S := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp h) k m

omit [Fintype K] in
theorem count_outside (h : Poisson.count (D.ask t) z = 0) (j : ℕ) :
    Poisson.count (D.ask j \ D.ask t) z = Poisson.count (D.ask j) z := by
  have b := count_le (inter_subset_right (s₁:=D.ask j) (s₂:=D.ask t)) z
  have a := count_parts (D.ask j) (D.ask t) z
  omega

omit [Fintype K] in
theorem solo_query (h : Poisson.count (D.ask t) z = 0) (a : D.Seen t j)
    (b : Poisson.count (D.ask j) z = 1) : ∃ d, D.shortOf t z j d := by
  obtain ⟨d,g⟩ := Multiset.card_eq_one.mp b
  have m := Multiset.mem_filter.mp (show d ∈ z.filter (· ∈ D.ask j) from
    g.symm ▸ Multiset.mem_singleton_self d)
  exact ⟨d,⟨a,m.1,mem_sdiff.mpr ⟨m.2,no_hit h m.1⟩,(count_outside h j).trans b⟩,b⟩

omit [Fintype K] in
theorem sole_add (b : k ∈ D.ask t) :
    D.sole t (k ::ₘ z) j d ↔ D.sole t z j d := by
  have a : k ∉ D.ask j \ D.ask t := fun h => (mem_sdiff.mp h).2 b
  simp only [sole,count_one,if_neg a,add_zero,Multiset.mem_cons]
  grind

omit [Fintype K] in
theorem covered_add (b : k ∈ D.ask t) :
    D.covered t (k ::ₘ z) ↔ D.covered t z := by
  simp [covered,count_one,b]

omit [Fintype K] in
theorem shortOf_add (b : k ∈ D.ask t) :
    D.shortOf t (k ::ₘ z) j d ↔ D.shortOf t z j d ∧ k ∉ D.ask j := by
  rw [shortOf,sole_add b,count_one,shortOf]
  by_cases a : k ∈ D.ask j
  · have u : D.sole t z j d → 1 ≤ Poisson.count (D.ask j) z :=
      fun g => g.2.2.2.symm.trans_le (count_le sdiff_subset _)
    simp only [a,if_true,not_true_eq_false,and_false,iff_false]
    rintro ⟨s,e⟩
    have := u s
    omega
  simp [a]

def missed (D : Tape K) (t : ℕ) (z : Multiset K) (k : K) :=
  (D.groups t z).filter (fun d => k ∉ D.insideSet t z d)

theorem mem_missed : d ∈ D.missed t z k ↔ d ∈ D.groups t z ∧ k ∉ D.insideSet t z d := mem_filter

theorem missed_iff (b : k ∈ D.ask t) :
    d ∈ D.missed t z k ↔ ∃ j, D.shortOf t z j d ∧ k ∉ D.ask j := by
  simp only [mem_missed,mem_inside,b,true_and,not_forall,exists_prop,mem_groups]
  exact ⟨And.right,fun ⟨j,l,n⟩ => ⟨⟨j,l⟩,j,l,n⟩⟩

theorem groups_add (b : k ∈ D.ask t) : D.groups t (k ::ₘ z) = D.missed t z k := by
  ext d
  simp only [mem_groups,shortOf_add b,missed_iff b]

theorem groups_sub (D : Tape K) (t : ℕ) (z : Multiset K) (k : K) :
    D.missed t z k ⊆ D.groups t z := filter_subset _ _

omit [Fintype K] in
theorem inside_add (b : k ∈ D.ask t) : D.insideSet t z d ⊆ D.insideSet t (k ::ₘ z) d := by
  intro u h
  exact mem_inside.mpr ⟨(mem_inside.mp h).1,fun j g =>
    (mem_inside.mp h).2 j ((shortOf_add b).mp g).1⟩

theorem groups_empty (h : Poisson.count (D.ask t) z = 0) :
    D.groups t z = ∅ ↔ ∀ j, D.Seen t j → Poisson.count (D.ask j) z ≠ 1 := by
  constructor
  · intro a j b c
    obtain ⟨d,g⟩ := solo_query h b c
    have m : d ∈ D.groups t z := mem_groups.mpr ⟨j,g⟩
    exact notMem_empty _ (a ▸ m)
  intro n
  exact eq_empty_iff_forall_notMem.mpr fun _ m => by
    obtain ⟨j,g⟩ := mem_groups.mp m
    exact n j g.1.1 g.2

#print axioms groups_add
end
end Aloha.Tape
