import CrossArea

/-! All position sets and both prices can be calculated from the
reduced multiset. The arbitrary ordering of the two groups is
immaterial to each of the three payment functions. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (D t)

def bridge (z : Multiset K) (d e : K) : Bridge K :=
  ⟨D.insideSet t z d,D.insideSet t z e,D.outsideSet t z d,D.outsideSet t z e,
    D.oneOther t z⟩

def blank (K : Type) : Bridge K := ⟨∅,∅,∅,∅,false⟩
variable {D t}

theorem ready.order (h : D.ready t z) : ∃ a : K × K,
    a.1 ≠ a.2 ∧ D.groups t z = {a.1,a.2} := by
  obtain ⟨u,v,b,e⟩ := card_eq_two.mp h.2.2.1
  exact ⟨(u,v),b,e⟩

variable (D t)
def shape (z : Multiset K) : Bridge K :=
  if h : D.ready t z then D.bridge t z h.order.choose.1 h.order.choose.2 else blank K

def flagged (k : K) (x : Multiset K) :=
  ∃ j, j < t ∧ k ∈ D.ask j ∧ Poisson.count (D.ask j) x = 2

def markPair (k l : K) (x : Multiset K) :=
  D.flagged t k (k ::ₘ l ::ₘ x) ∧ D.flagged t l (k ::ₘ l ::ₘ x)

def crossSource (w : K → ℝ) (n : Profile) (k l : K) (x : Multiset K) :=
  if D.markPair t k l x then (D.shape t x).source w (len w (D.ask t)) n k l else 0

def crossPair (w : K → ℝ) (n : Profile) (k l : K) (x : Multiset K) :=
  (D.shape t x).target w (len w (D.ask t)) n k l

def crossSingle (w : K → ℝ) (n : Profile) (k : K) (x : Multiset K) :=
  (D.shape t x).single w (len w (D.ask t)) n k

def crossBill (w : K → ℝ) (n : Profile) (x : Multiset K) :=
  pairs (D.crossPair t w n) x + pick (D.crossSingle t w n) x

variable {D t}
theorem shape_eq (h : D.ready t z) (m : D.groups t z = {d,e}) :
    D.shape t z = D.bridge t z d e ∨ D.shape t z = (D.bridge t z d e).flip := by
  obtain ⟨b,a⟩ := h.order.choose_spec
  have p := a.symm.trans m
  have u := show h.order.choose.1 ∈ ({d,e} : Finset K) from
    p ▸ (mem_insert_self h.order.choose.1 {h.order.choose.2})
  have v := show h.order.choose.2 ∈ ({d,e} : Finset K) from
    p ▸ (mem_insert_of_mem (mem_singleton_self h.order.choose.2) :
        h.order.choose.2 ∈ ({h.order.choose.1,h.order.choose.2} : Finset K))
  simp only [mem_insert,mem_singleton] at u v
  rw [shape,dif_pos h]
  rcases u with g|g <;> rcases v with f|f
  · exact False.elim (b (g.trans f.symm))
  · left; rw [g,f]
  · right; rw [g,f]; rfl
  exact False.elim (b (g.trans f.symm))

theorem source_eq (h : D.ready t z) (m : D.groups t z = {d,e}) (w : K → ℝ) (a : ℝ) (n : Profile) :
    (D.shape t z).source w a n = (D.bridge t z d e).source w a n := by
  rcases shape_eq h m with g|g <;> rw [g]
  exact Bridge.flip_source _ _ _ _

theorem crossPair_eq (h : D.ready t z) (m : D.groups t z = {d,e}) (w : K → ℝ) (n : Profile)
    (k l : K) : D.crossPair t w n k l z = (D.bridge t z d e).target w (len w (D.ask t)) n k l := by
  unfold crossPair
  rcases shape_eq h m with g|g <;> rw [g]
  rw [Bridge.flip_target]

theorem crossSingle_eq (h : D.ready t z) (m : D.groups t z = {d,e}) (w : K → ℝ) (n : Profile)
    (k : K) : D.crossSingle t w n k z = (D.bridge t z d e).single w (len w (D.ask t)) n k := by
  unfold crossSingle
  rcases shape_eq h m with g|g <;> rw [g]
  rw [Bridge.flip_single]

theorem blank_source (h : ¬ D.ready t z) :
    (D.shape t z).source w (len w (D.ask t)) n k l = 0 := by
  simp [shape,h,blank,Bridge.source,Bridge.rect,onRect]

theorem blank_pair (h : ¬ D.ready t z) : D.crossPair t w n k l z = 0 := by
  simp [crossPair,shape,h,blank,Bridge.target,Bridge.rect,Bridge.left,Bridge.right,onRect]

theorem blank_single (h : ¬ D.ready t z) : D.crossSingle t w n k z = 0 := by
  simp [crossSingle,shape,h,blank,Bridge.single]

theorem crossSource_nn (D : Tape K) (wn : 0 ≤ w) (t : ℕ) (n : Profile)
    (k l : K) (z : Multiset K) : 0 ≤ D.crossSource t w n k l z := by
  unfold crossSource
  split
  · exact Bridge.source_nn _ _ _ _ wn _ _
  exact le_rfl

#print axioms source_eq
end
end Aloha.Tape
