import MarkedStage

/-! A label consists of the index of a bin and the position in it.
The same script is applied separately to each bin. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable {I : Type}

def bin (i : I) (z : I × K) : Option K := if z.1 = i then some z.2 else none

theorem separate {i j : I} (ne : i ≠ j) (z : I × K) (a b : K)
    (u : bin i z = some a) (v : bin j z = some b) : False := by
  simp [bin] at u v
  exact ne (u.1.symm.trans v.1)

theorem one_bin (i : I) (z : Multiset (I × K)) :
    z.filterMap (bin i) = retained (fun _ => {i}) z := by
  induction z using Multiset.induction_on with
  | empty => simp [retained,takeSet]
  | cons a z ih =>
    simp only [retained] at ih ⊢
    by_cases q : a.1 = i
    · have h : bin i a = some a.2 := if_pos q
      rw [Multiset.filterMap_cons_some _ _ _ h,ih]
      simp [take_cons,q]
    · have h : bin i a = none := if_neg q
      rw [Multiset.filterMap_cons_none _ _ h,ih]
      simp [take_cons,q]

theorem draw_bin [Fintype I] [Fintype K] (w : I → ℝ) {q : K → ℝ} (qt : size q = 1)
    (n : ℕ) (i : I) (f : Multiset K → ℝ) :
    draw (marked w q) n (fun z => f (z.filterMap (bin i))) =
      draw w n (fun x => draw q (takeSet {i} x).card f) := by
  simp only [one_bin]
  exact draw_mark w qt n (fun _ => {i}) (fun _ y => f y)

namespace Script
variable (s : Script K)

def many : List I → Script (I × K)
  | [] => .stop
  | i::l => (s.pull (bin i)).seq (many l)

theorem time_many (l : List I) (h : l.Nodup) (x : Multiset (I × K)) :
    (s.many l).time x = ∑ i ∈ l.toFinset, s.time (x.filterMap (bin i)) := by
  induction l generalizing x with
  | nil => simp [many,time,run]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [many,time_seq,time_pull,ih b,List.toFinset_cons,sum_insert (by simpa)]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [s.outside (bin i) x (bin j)
        (separate (fun v => a (v ▸ List.mem_toFinset.mp hj)))]

theorem delivered_many (l : List I) (h : l.Nodup) (x : Multiset (I × K)) :
    (s.many l).delivered x = ∑ i ∈ l.toFinset, s.delivered (x.filterMap (bin i)) := by
  induction l generalizing x with
  | nil => simp [many,delivered,run]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [many,delivered_seq,delivered_pull,ih b,List.toFinset_cons,sum_insert (by simpa)]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [s.outside (bin i) x (bin j)
        (separate (fun v => a (v ▸ List.mem_toFinset.mp hj)))]

variable [Fintype I]

def allBins (I : Type) [Fintype I] := s.many (univ : Finset I).toList

theorem time_binned (x : Multiset (I × K)) :
    (s.allBins I).time x = ∑ i, s.time (x.filterMap (bin i)) := by
  rw [allBins,time_many _ _ (nodup_toList _),toList_toFinset]

theorem delivered_binned (x : Multiset (I × K)) :
    (s.allBins I).delivered x = ∑ i, s.delivered (x.filterMap (bin i)) := by
  rw [allBins,delivered_many _ _ (nodup_toList _),toList_toFinset]

end Script
end
end Aloha.Access
