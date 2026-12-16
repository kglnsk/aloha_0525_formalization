import Record

/-! Nothing read from times strictly before t changes when a query
or a public answer is appended to the chronological record. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {E F : Tape K} {i j : ℕ} {S : Finset K} {b : Prop}

namespace Agrees
variable (a : D.Agrees E t)
include a

section
omit [Fintype K]

theorem clean (h : D.Clean t) : E.Clean t := by
  intro i j l u q
  rw [← a.ask _ (l.trans u),← a.ask _ u]
  exact h l u (mt (a.busy i (l.trans u)).mp q)

theorem matched (m : D.Matches t x) : E.Matches t x := by
  intro i h
  rw [← a.ask i h,← a.busy i h]
  exact m i h

theorem pending (k : K) : D.pending t k ↔ E.pending t k := by
  constructor
  · intro h i l n
    rw [← a.ask _ l]
    exact h i l (mt (a.busy i l).mp n)
  intro h i l n
  rw [a.ask _ l]
  exact h i l (mt (a.busy i l).mpr n)

theorem seen (i : ℕ) : D.Seen t i ↔ E.Seen t i :=
  and_congr_right (fun l => a.busy i l)

theorem collisions (x : Multiset K) : D.collisions t x ↔ E.collisions t x := by
  constructor
  · intro h i g
    rw [← a.ask _ g.1]
    exact h _ ((a.seen _).mpr g)
  intro h i g
  rw [a.ask _ g.1]
  exact h _ ((a.seen _).mp g)

theorem catalog (p : D.Catalog t W) : E.Catalog t W := by
  constructor
  · intro i
    obtain ⟨j,g,q⟩ := p.word i
    exact ⟨j,(a.seen j).mp g,(a.ask j g.1).symm.trans q⟩
  intro j u
  obtain ⟨i,g⟩ := p.tape j ((a.seen j).mpr u)
  exact ⟨i,g.trans (a.ask j u.1)⟩

theorem journal (x : Multiset K) : D.journal t x = E.journal t x := by
  unfold Tape.journal
  congr 1 <;> funext i <;> rw [a.seen i] <;> split
  all_goals first | rfl | rw [a.ask i (by exact (by assumption : E.Seen t i).1)]

end

theorem region : D.U t = E.U t := by
  ext k
  rw [memU,memU,a.pending]

theorem represents (p : D.Represents t W) : E.Represents t W :=
  ⟨a.clean p.clean,fun S => by rw [← a.region]; exact p.vacant S,
    fun x => (p.known x).trans (a.collisions x),fun x h => a.matched (p.sound x h)⟩

#print axioms journal
#print axioms represents
end Agrees

end
end Aloha.Tape
