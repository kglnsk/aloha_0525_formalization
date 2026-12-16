import RealNull

/-! Record the current query after the public prefix. For estimates
at this node the collision flag is still false. It is filled in for
the continuation according to the answer. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {E F : Tape K} {i j : ℕ} {S : Finset K} {b : Prop}

def start (K : Type) : Tape K := ⟨fun _ => ∅,fun _ => False⟩

def record (D : Tape K) (t : ℕ) (S : Finset K) (b : Prop) : Tape K where
  ask i := if i < t then D.ask i else if i = t then S else ∅
  busy i := if i < t then D.busy i else i = t ∧ b

def clip (D : Tape K) (t : ℕ) := D.record t (D.ask t) False

structure Agrees (D E : Tape K) (t : ℕ) : Prop where
  ask : ∀ i, i < t → D.ask i = E.ask i
  busy : ∀ i, i < t → (D.busy i ↔ E.busy i)

section
omit [Fintype K]

@[simp] theorem record_now : (D.record t S b).ask t = S := by simp [record]

@[simp] theorem record_busy : (D.record t S b).busy t ↔ b := by simp [record]

theorem record_stop (D : Tape K) (t : ℕ) (S : Finset K) (b : Prop) : (D.record t S b).Ends t :=
  fun i a => by simp [record,a.not_gt,a.ne']

theorem record_agrees (D : Tape K) (t : ℕ) (S : Finset K) (b : Prop) :
    D.Agrees (D.record t S b) t :=
  ⟨fun i a => by simp [record,a],fun i a => by simp [record,a]⟩

theorem clip_agrees (D : Tape K) (t : ℕ) : D.Agrees (D.clip t) t :=
  D.record_agrees t (D.ask t) False

theorem clip_stop (D : Tape K) (t : ℕ) : (D.clip t).Ends t :=
  D.record_stop t _ _

theorem clip_mask (h : i ≤ t) : (D.clip t).ask i = D.ask i := by
  rcases h.lt_or_eq with a|rfl
  · exact ((D.clip_agrees _).ask _ a).symm
  exact record_now

theorem clip_through {P : Type} (D : Tape K) (t : ℕ) (loc : P → K) :
    Through (D.history loc) ((D.clip t).history loc) t := by
  intro i h
  funext u
  simp only [history,clip_mask h]

theorem clip_lengths (w : K → ℝ) (h : i ≤ t) :
    (D.clip t).lengths w i = D.lengths w i := by rw [lengths,clip_mask h]; rfl

theorem Agrees.symm (a : D.Agrees E t) : E.Agrees D t :=
  ⟨fun i h => (a.ask i h).symm,fun i h => (a.busy i h).symm⟩

theorem Agrees.trans (a : D.Agrees E t) (b : E.Agrees F t) : D.Agrees F t :=
  ⟨fun i h => (a.ask i h).trans (b.ask i h),fun i h => (a.busy i h).trans (b.busy i h)⟩

theorem Agrees.same (a : D.Agrees E t) (h : i ≤ t) (S : Finset K) (b : Prop) :
    D.record i S b = E.record i S b := by
  unfold record
  congr 1
  · funext j
    by_cases q : j < i
    · rw [a.ask j (q.trans_le h)]
    simp [q]
  funext j
  by_cases q : j < i
  · rw [propext (a.busy j (q.trans_le h))]
  simp [q]

theorem Agrees.clip_eq (a : D.Agrees E t) (h : i < t) : D.clip i = E.clip i := by
  rw [clip,clip,a.ask i h,a.same h.le]

theorem current_clip : (D.record t S b).clip t = D.record t S False := by
  rw [clip,record_now,(D.record_agrees t S b).symm.same le_rfl]

end

#print axioms clip_through
#print axioms current_clip

end
end Aloha.Tape
