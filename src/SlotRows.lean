import SlotBand

/-! Row-by-row expansion of the price charged to the actual query.
The first row alone can extend beyond the active orders. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Pricing
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] (D : Tape K) (t i : ℕ) {w : K → ℝ} (wn : 0 ≤ w)
  (n : Profile)

def length (w : K → ℝ) := len (part w (D.U t)) (D.ask t)
def slice (x : Multiset K) : Slice (D.length t w) :=
  (D.band t i x).data (part_nn wn _)

def oneOther (x : Multiset K) := decide (Poisson.count (D.ask t) x = 1)

def listed (k l : K) (x : Multiset K) :=
  D.pending t k ∧ D.pending t l ∧ D.origin t i x ∧ Poisson.count (D.ask t) x ≤ 1

def together (k l : K) (x : Multiset K) :=
  D.listed t i k l x ∧ k ∈ Band.entrance (D.rect t i x) (D.ask t) (D.oneOther t x) ∧
    l ∈ (D.rect t i x).S ∩ D.ask t

def separate (k l : K) (x : Multiset K) :=
  D.listed t i k l x ∧ k ∈ (D.rect t i x).S ∩ D.ask t ∧
    l ∈ (D.rect t i x).S \ D.ask t

def remote (k l : K) (x : Multiset K) :=
  D.listed t i k l x ∧ k ∈ (D.band t i x).T ∧ l ∈ (D.rect t i x).S \ D.ask t

def excluded (k l : K) (x : Multiset K) :=
  D.listed t i k l x ∧ k ∈ (D.band t i x).excluded ∧ l ∈ (D.rect t i x).S ∩ D.ask t

def firstRow (k l : K) (x : Multiset K) :=
  if D.together t i k l x then
    (if D.oneOther t x then n.C1+n.G1 else n.C0+n.G0)/2 else 0

def secondRow (k l : K) (x : Multiset K) :=
  if D.separate t i k l x then
    (D.slice t i wn x).charge n (D.oneOther t x) (D.category t l x) else 0

def thirdRow (k l : K) (x : Multiset K) :=
  if D.remote t i k l x then
    (D.slice t i wn x).third n (D.oneOther t x) (D.category t l x) / 2 else 0

def fourthRow (k l : K) (x : Multiset K) :=
  if D.excluded t i k l x then Price.delta*Matrix.tauMax else 0

def totalRow (t : ℕ) (g : ℕ → K → K → Multiset K → ℝ) (z : Multiset K) :=
  ∑ i ∈ range t, pairs (g i) z

def direct (z : Multiset K) :=
  totalRow t (fun j => D.firstRow t j n) z +
  totalRow t (fun j => D.fourthRow t j) z +
  totalRow t (fun j => D.secondRow t j wn n) z

def third (z : Multiset K) := totalRow t (fun j => D.thirdRow t j wn n) z

theorem length_eq (c : D.Clean (t+1)) (w : K → ℝ) : D.length t w = len w (D.ask t) := by
  rw [length,len_part,inter_eq_left.mpr (D.subset c)]

theorem row_formula [Schedule] (c : D.Clean (t+1)) (h : 0 < D.length t w)
    (k l : K) (x : Multiset K) :
    (if D.pending t k ∧ D.pending t l then D.invoice t i wn k l x else 0) =
      let m := Schedule.row (D.length t w)
      D.firstRow t i m k l x + D.fourthRow t i k l x +
      (D.secondRow t i wn m k l x + D.thirdRow t i wn m k l x) := by
  let m := Schedule.row (D.length t w)
  have f : (if D.pending t k ∧ D.pending t l then D.invoice t i wn k l x else 0) =
      if D.listed t i k l x then
        (D.band t i x).payment (part_nn wn (D.U t)) m (D.oneOther t x) k l else 0 := by
    rw [invoice,← length,if_neg h.ne',Log.bill,D.origin_iff,D.rest_count c]
    unfold listed oneOther
    by_cases g : D.pending t k ∧ D.pending t l
    · simp only [g.1,g.2,true_and]
      by_cases q : D.origin t i x
      · simp only [q,true_and]
        rcases (show Poisson.count (D.ask t) x = 0 ∨ Poisson.count (D.ask t) x = 1 ∨
            2 ≤ Poisson.count (D.ask t) x by omega) with z|z|z
        · rw [z]; rfl
        · rw [z]; rfl
        simp [byCount,show Poisson.count (D.ask t) x ≠ 0 by omega,
          show Poisson.count (D.ask t) x ≠ 1 by omega,show ¬Poisson.count (D.ask t) x ≤ 1 by omega]
      simp [q]
    simp [g,← and_assoc]
  rw [f]
  simp only [firstRow,fourthRow,secondRow,thirdRow,together,excluded,separate,remote]
  by_cases a : D.listed t i k l x
  · simp only [a,true_and]
    rfl
  simp [a]

theorem table_rows [Schedule] (c : D.Clean (t+1)) (h : 0 < D.length t w) (z : Multiset K) :
    D.table t wn z =
      D.direct t wn (Schedule.row (D.length t w)) z +
      D.third t wn (Schedule.row (D.length t w)) z := by
  let n := Schedule.row (D.length t w)
  have e (i : ℕ) :
      D.paymentAt t wn i z = pairs (D.firstRow t i n) z + pairs (D.fourthRow t i) z +
      (pairs (D.secondRow t i wn n) z + pairs (D.thirdRow t i wn n) z) := by
    rw [payment_orders,← pairs_add,← pairs_add,← pairs_add]
    exact pairs_congr fun k l x _ => D.row_formula t i wn c h k l x
  simp only [table,direct,third,totalRow,e,sum_add_distrib,n,add_assoc]

variable {D t i} {x : Multiset K} {k l : K}

theorem listed.start (g : D.listed t i k l x) (r : k ∈ (D.rect t i x).R)
    (s : l ∈ (D.rect t i x).S) : D.active t i k l x :=
  D.start_active _ _ g.2.2.1 g.1 g.2.1 r s

theorem remote.active (g : D.remote t i k l x) : D.active t i k l x :=
  g.1.start (mem_sdiff.mp ((D.band t i x).large g.2.1)).1 (mem_sdiff.mp g.2.2).1

theorem remote.out (g : D.remote t i k l x) : k ∉ D.ask t ∧ l ∉ D.ask t :=
  ⟨(mem_sdiff.mp ((D.band t i x).large g.2.1)).2,(mem_sdiff.mp g.2.2).2⟩

theorem separate.active (g : D.separate t i k l x) : D.active t i k l x :=
  g.1.start ((D.rect t i x).sub (mem_inter.mp g.2.1).1) (mem_sdiff.mp g.2.2).1

theorem excluded.active (g : D.excluded t i k l x) : D.active t i k l x :=
  g.1.start (mem_sdiff.mp (mem_sdiff.mp g.2.1).1).1 (mem_inter.mp g.2.2).1

#print axioms table_rows
end
end Aloha.Tape
