import ReserveNet

/-! A group is indexed by the atom of its unique exterior occurrence.
An atom with repeated occurrences in a query can never supply its sole
exterior occurrence. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x : Multiset K} {u : K}

variable (D t)

def sole (z : Multiset K) (j : ℕ) (d : K) :=
  D.Seen t j ∧ d ∈ z ∧ d ∈ D.ask j \ D.ask t ∧ Poisson.count (D.ask j \ D.ask t) z = 1

def shortOf (z : Multiset K) (j : ℕ) (d : K) :=
  D.sole t z j d ∧ Poisson.count (D.ask j) z = 1

def groups (z : Multiset K) := univ.filter (fun d => ∃ j, D.shortOf t z j d)

def insideSet (z : Multiset K) (d : K) :=
  (D.ask t).filter (fun k => ∀ j, D.shortOf t z j d → k ∈ D.ask j)

def outsideSet (z : Multiset K) (d : K) :=
  (D.U t \ D.ask t).filter (fun k => ∀ j, D.sole t z j d → k ∈ D.ask j)

def covered (z : Multiset K) :=
  ∀ j, D.Seen t j → 0 < Poisson.count (D.ask j \ D.ask t) z

def ready (z : Multiset K) :=
  D.covered t z ∧ Poisson.count (D.ask t) z ≤ 1 ∧ (D.groups t z).card = 2 ∧
  ∀ d ∈ D.groups t z, D.pending t d

variable {D t} {k d : K} {j : ℕ} {z : Multiset K}

theorem mem_groups : d ∈ D.groups t z ↔ ∃ j, D.shortOf t z j d := by simp [groups]

omit [Fintype K] in
theorem mem_inside : k ∈ D.insideSet t z d ↔
    k ∈ D.ask t ∧ ∀ j, D.shortOf t z j d → k ∈ D.ask j := mem_filter

theorem mem_outsideSet : k ∈ D.outsideSet t z d ↔
    (D.pending t k ∧ k ∉ D.ask t) ∧ ∀ j, D.sole t z j d → k ∈ D.ask j := by
  simp [outsideSet,memU]

omit [Fintype K] in
theorem inside_sub (D : Tape K) (t : ℕ) (z : Multiset K) (d : K) :
    D.insideSet t z d ⊆ D.ask t := filter_subset _ _

omit [Fintype K] in
theorem covered.shorter (c : D.covered t z) (s : D.Seen t j)
    (h : Poisson.count (D.ask j) z ≤ 1) : ∃ d, D.shortOf t z j d := by
  have p := c j s
  have e := count_le (sdiff_subset (s:=D.ask j) (t:=D.ask t)) z
  have m := Multiset.card_pos.mp p
  obtain ⟨d,a⟩ := Multiset.exists_mem_of_ne_zero (show
    z.filter (· ∈ D.ask j \ D.ask t) ≠ 0 from m)
  exact ⟨d,⟨s,(Multiset.mem_filter.mp a).1,(Multiset.mem_filter.mp a).2,by omega⟩,by omega⟩

omit [Fintype K] in
theorem sole.unique {e : K} (h : D.sole t z j d) (k : D.sole t z j e) : d = e := by
  have w := Multiset.card_eq_one.mp h.2.2.2
  obtain ⟨a,u⟩ := w
  have p := (Multiset.mem_filter (p:=fun x => x ∈ D.ask j \ D.ask t)).mpr ⟨h.2.1,h.2.2.1⟩
  have q := (Multiset.mem_filter (p:=fun x => x ∈ D.ask j \ D.ask t)).mpr ⟨k.2.1,k.2.2.1⟩
  rw [u,Multiset.mem_singleton] at p q
  exact p.trans q.symm

#print axioms covered.shorter
end
end Aloha.Tape
