import JoinedGroups

/-! On configurations avoiding E, a two-point charge requires both
classes. A point in one class misses precisely the other group. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


variable (g : D.groups t z = {d,e})

include g in
theorem wing_misses (m : k ∈ D.wing t z d e) :
    D.missed t z k = {e} := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  ext l
  rw [mem_missed,g,mem_insert,mem_singleton]
  exact ⟨fun h => h.1.resolve_left (fun f => h.2 (f.symm ▸ a)),by
    rintro rfl
    exact ⟨Or.inr rfl,b⟩⟩

omit [Fintype K] in
theorem wing_disjoint (D : Tape K) (t : ℕ) (z : Multiset K) (d e : K) :
    Disjoint (D.wing t z d e) (D.wing t z e d) :=
  disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1

namespace Catalog
variable (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0)
  (r : D.ready t z) (o : ¬meets (W.window z).E x)
include p h r g o

theorem on_wing (a : k ∈ x) (m : k ∈ D.insideSet t z d) : k ∈ D.wing t z d e := by
  refine mem_sdiff.mpr ⟨m,fun b => o ⟨k,a,?_⟩⟩
  have q := mem_inter.mpr ⟨m,b⟩
  rw [p.both_inside h r.1 g] at q
  exact (mem_inter.mp q).1

theorem on_both (a : k ∈ x) (b : l ∈ x) (m : k ∈ D.insideSet t z d)
    (n : l ∈ D.insideSet t z e) : both (D.wing t z d e) (D.wing t z e d) x :=
  ⟨⟨k,a,p.on_wing g h r o a m⟩,⟨l,b,p.on_wing (g.trans (pair_comm d e)) h r o b n⟩⟩

theorem charge_both (a : k ∈ x) (b : l ∈ x) (u : D.crossPair t w n k l z ≠ 0) :
    both (D.wing t z d e) (D.wing t z e d) x := by
  rw [empty_rect h r g] at u
  rcases Bridge.rect_support u with i|i
  · exact p.on_both g h r o a b i.1 i.2
  exact p.on_both g h r o b a i.2 i.1

#print axioms charge_both
end Catalog

end
end Aloha.Tape
