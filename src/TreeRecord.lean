import RecordPast

/-! Every branch carries the public word and a chronological record.
The latter is extended through the current query only. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {E F : Tape K} {i j : ℕ} {S : Finset K} {b : Prop}

structure Prefix (D : Tape K) (t : ℕ) (W : Reference.Word K J I) : Prop where
  represents : D.Represents t W
  catalog : D.Catalog t W
  stop : ∀ i, t ≤ i → D.ask i = ∅

theorem initial_prefix (K : Type) [Fintype K] :
    (start K).Prefix 0 (Reference.Word.empty K) :=
  ⟨Represents.start _,Catalog.start _,fun _ _ => rfl⟩

namespace Prefix
variable (p : D.Prefix t W) (f : W.Fresh S)
include p

theorem at_node (S : Finset K) (b : Prop) : (D.record t S b).Represents t W :=
  (D.record_agrees t S b).represents p.represents

theorem at_catalog (S : Finset K) (b : Prop) : (D.record t S b).Catalog t W :=
  (D.record_agrees t S b).catalog p.catalog

include f

theorem clean (b : Prop) : (D.record t S b).Clean (t+1) :=
  (p.at_node S b).clean_next (by rw [record_now]; exact f)

variable [Schedule]

theorem quiet (w : K → ℝ) : (D.record t S False).Prefix (t+1) (W.next₀ w S) := by
  let R := D.record t S False
  have n : ¬R.busy t := record_busy.mp
  refine ⟨?_,(p.at_catalog S False).clear rfl n,D.record_stop t S False⟩
  have q := (p.at_node S False).quiet (by rw [record_now]; exact f) n
  rw [record_now] at q
  exact q _

theorem deliver (w : K → ℝ) : (D.record t S False).Prefix (t+1) (W.next₁ w S) := by
  let R := D.record t S False
  have n : ¬R.busy t := record_busy.mp
  refine ⟨?_,(p.at_catalog S False).clear rfl n,D.record_stop t S False⟩
  have q := (p.at_node S False).deliver (by rw [record_now]; exact f) n
  rw [record_now] at q
  exact q _

theorem collide (w : K → ℝ) : (D.record t S True).Prefix (t+1) (W.next₂ w S) := by
  have a : (D.record t S True).busy t := record_busy.mpr trivial
  have q := (p.at_node S True).collide (by rw [record_now]; exact f) a
  have r := (p.at_catalog S True).collide a
  rw [record_now] at q r
  exact ⟨q _,r _,D.record_stop t S True⟩

theorem node_integral (wn : 0 ≤ w) :
    W.integral w ((D.record t S False).compensated t wn W) ≤ 0 :=
  (p.at_node _ _).compensated_integral (p.at_catalog _ _) (by rw [record_now]; exact f) wn

#print axioms quiet
#print axioms collide
#print axioms node_integral
end Prefix

end
end Aloha.Tape
