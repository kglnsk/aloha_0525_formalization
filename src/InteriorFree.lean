import TripleTriangle

/-! No outstanding old requirements. All current participants are
fresh and only the idle, singleton and triple allowances remain. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


theorem Catalog.unrestricted (p : D.Catalog t W) (h : Poisson.count (D.ask t) z = 0) :
    (W.window z).unrestricted ↔ D.covered t z ∧ D.groups t z = ∅ := by
  rw [p.free,groups_empty h]
  simp only [Tape.covered,count_outside h]
  exact ⟨fun f => ⟨fun i e => by have := f i e; omega,fun i e => by have := f i e; omega⟩,
    fun ⟨a,b⟩ i e => by have := a i e; have := b i e; omega⟩

theorem small_groups (r : (D.groups t z).card ≤ 1) : ¬ D.ready t z :=
  fun a => by have := a.2.2.1; omega

theorem small_single (r : (D.groups t z).card ≤ 1) (a : k ∈ D.ask t) :
    D.crossSingle t w n l (k ::ₘ z) = 0 := by
  apply blank_single
  apply small_groups
  rw [groups_add a]
  exact (card_le_card (D.groups_sub t z k)).trans r

theorem small_pair (h : Poisson.count (D.ask t) z = 0) (r : (D.groups t z).card ≤ 1)
    (a : k ∈ D.ask t) (b : l ∈ D.ask t) : D.crossBill t w n (k ::ₘ l ::ₘ z) = 0 := by
  rw [pair_cross h,blank_pair (small_groups r),small_single r a,small_single r b]
  ring

end
end Aloha.Tape

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem free_pair (w : A.Valid) (h : Time.Pair A.H t u v) (a : Fresh A.H t u)
    (b : Fresh A.H t v) : A.slotCost W = A.crossFee - A.grossAt := by
  rw [pair_cost w h,bill_fresh a,bill_fresh b,restored_mixed h b,reserved_fresh a,
    counterFee,h.free_charge a b]
  ring

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  (openB : (W.window z).unrestricted)
include s

theorem small_cross (h : Time.Pair A.H t u v) (e : (A.tape.groups t z).card ≤ 1) :
    A.crossFee = 0 := by
  rw [crossFee,s.pair_full h]
  exact Tape.small_pair s.out e h.left h.right

include w p openB
theorem unrestricted_single (h : x.card = 1) : A.slotCost W ≤ A.n.g1 := by
  obtain ⟨u,g⟩ := of_one (s.ar.trans h)
  exact free_cost w g (s.all_fresh w.2.1 p openB g.hit)

theorem unrestricted_many (h : 2 ≤ x.card) :
    A.slotCost W ≤ if x.card = 3 then initial A.a else 0 := by
  obtain ⟨c,e⟩ := (p.unrestricted s.out).mp openB
  by_cases a : x.card = 3
  · obtain ⟨u,v,y,g⟩ := of_three (s.ar.trans a)
    rw [if_pos a,s.triple_discount w c g (s.all_fresh w.2.1 p openB g.mid)
      (s.all_fresh w.2.1 p openB g.right)]
  rw [if_neg a]
  by_cases b : x.card = 2
  · obtain ⟨u,v,g⟩ := of_two (s.ar.trans b)
    rw [free_pair w g (s.all_fresh w.2.1 p openB g.left) (s.all_fresh w.2.1 p openB g.right),
      s.small_cross g (by rw [e,card_empty]; decide)]
    exact sub_nonpos.mpr (gross_nonneg _ _ _)
  exact (many_cost w (by rw [s.ar]; omega)).le

#print axioms unrestricted_many
end Parts

end
end Aloha.Frame
