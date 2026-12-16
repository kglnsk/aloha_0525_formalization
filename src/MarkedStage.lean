import MarkDraw

/-! Composition with a fresh iid label. If the first phase leaves m
packets, the next phase sees exactly m independent new labels. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable [Fintype L] [Fintype K] {w : K → ℝ} {q : L → ℝ}

theorem avg_mark (w : K → ℝ) (qt : size q = 1) (R : Multiset K → Set K)
    (f : Multiset K → Multiset L → ℝ) :
    avg (marked w q) (fun z => f (z.map Prod.fst) (retained R z)) =
      avg w (fun x => draw q (takeSet (R x) x).card (f x)) := by
  simp only [avg,U,marked_mass w qt,draw_vol,draw_mark w qt]

theorem avg_fst (w : K → ℝ) (qt : size q = 1) (f : Multiset K → ℝ) :
    avg (marked w q) (fun z => f (z.map Prod.fst)) = avg w f := by
  simpa only [draw_const qt] using
    avg_mark w qt (fun _ => Set.univ) (fun x _ => f x)

theorem avg_retained (w : K → ℝ) (qt : size q = 1) (s : Script K) (f : Multiset L → ℝ) :
    avg (marked w q) (fun z => f (((s.read Prod.fst).rest z).map Prod.snd)) =
      avg w (fun x => draw q (s.rest x).card f) := by
  simp only [Script.rest_read]
  exact avg_mark w qt (fun x => (s.run x).keep) (fun _ y => f y)

namespace Script
variable (s : Script K) (t : Script L)

def stage := (s.read (Prod.fst : K × L → K)).seq (t.read Prod.snd)

theorem time_stage (wn : 0 ≤ w) (qn : 0 ≤ q) (qt : size q = 1) :
    avg (marked w q) (s.stage t).time =
      avg w s.time + avg w (fun x => draw q (s.rest x).card t.time) := by
  simp only [stage,funext (time_seq _ _)]
  rw [avg_add (marked_nn wn qn) (time_bdd _) ((time_bdd _).comp _)]
  simp only [funext (fun z => time_read s z (Prod.fst : K × L → K)),avg_fst w qt]
  simp only [time_read]
  rw [avg_retained w qt]

theorem delivered_stage (wn : 0 ≤ w) (qn : 0 ≤ q) (qt : size q = 1) :
    avg (marked w q) (s.stage t).delivered =
      avg w s.delivered + avg w (fun x => draw q (s.rest x).card t.delivered) := by
  simp only [stage,funext (delivered_seq _ _)]
  rw [avg_add (marked_nn wn qn) (wins_bdd _) ((wins_bdd _).comp _)]
  simp only [funext (fun z => delivered_read s z (Prod.fst : K × L → K)),avg_fst w qt]
  simp only [delivered_read]
  rw [avg_retained w qt]

omit [Fintype L] [Fintype K] in
/-- Stop if the extra cost reaches the depth of the cleanup. If
that has not happened, a completed cleanup has certified the
whole input. -/
theorem stage_clears {h : ℕ} (p : ∀ y, (t.run y).slots < h → (t.run y).keep = ∅)
    (x : Multiset (K × L)) (u : ((s.stage t).run x).slots < h) :
    ((s.stage t).run x).keep = ∅ := by
  let z := (s.read (Prod.fst : K × L → K)).rest x
  rw [stage,run_seq] at u ⊢
  have a : ((t.read Prod.snd).run z).slots < h :=
    lt_of_le_of_lt (Nat.le_add_left _ _) u
  have b : ((t.read Prod.snd).run z).keep = ∅ := by
    rw [read,run_pull,Multiset.filterMap_eq_map] at a ⊢
    simp only [Outcome.pull] at a ⊢
    rw [p _ a]
    ext; simp [liftKeep]
  change _ ∩ ((t.read Prod.snd).run z).keep = ∅
  rw [b,Set.inter_empty]

#print axioms time_stage
end Script
end
end Aloha.Access
