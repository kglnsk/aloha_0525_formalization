import AccessScript

/-! Running a script on a subset of the input, using only a function
of the labels. Scripts assigned to disjoint subsets cannot affect
one another's inputs. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

def select (f : X → Option K) (S : Set K) : Set X := {x | ∃ k ∈ S, f x = some k}

def liftKeep (f : X → Option K) (S : Set K) : Set X :=
  {x | ∀ k, f x = some k → k ∈ S}

def Outcome.pull (f : X → Option K) (a : Outcome K) : Outcome X :=
  ⟨a.slots,a.wins,liftKeep f a.keep⟩

theorem take_cons (S : Set K) (a : K) (x : Multiset K) :
    takeSet S (a ::ₘ x) = if a ∈ S then a ::ₘ takeSet S x else takeSet S x := by
  by_cases q : a ∈ S
  · rw [if_pos q]; exact Multiset.filter_cons_of_pos _ q
  · rw [if_neg q]; exact Multiset.filter_cons_of_neg _ q

theorem filter_select (f : X → Option K) (S : Set K) (x : Multiset X) :
    (takeSet (select f S)ᶜ x).filterMap f = takeSet Sᶜ (x.filterMap f) := by
  induction x using Multiset.induction_on with
  | empty => simp [takeSet]
  | cons a x ih =>
    cases e : f a with
    | none =>
      have u : a ∉ select f S := by simp [select,e]
      simp only [take_cons,Set.mem_compl_iff,not_false_eq_true,u,if_true,Multiset.filterMap_cons_none _ _ e,ih]
    | some k =>
      have u : a ∈ select f S ↔ k ∈ S := by simp [select,e]
      by_cases q : k ∈ S <;>
        simp only [take_cons,Set.mem_compl_iff,not_false_eq_true,not_true_eq_false,u,q,↓reduceIte,
          Multiset.filterMap_cons_some _ _ _ e,ih]

theorem card_select (f : X → Option K) (S : Set K) (x : Multiset X) :
    (takeSet (select f S) x).card = (takeSet S (x.filterMap f)).card := by
  induction x using Multiset.induction_on with
  | empty => simp [takeSet]
  | cons a x ih =>
    cases e : f a with
    | none =>
      have u : a ∉ select f S := by simp [select,e]
      simp only [take_cons,u,if_false,Multiset.filterMap_cons_none _ _ e,ih]
    | some k =>
      have u : a ∈ select f S ↔ k ∈ S := by simp [select,e]
      by_cases q : k ∈ S <;>
        simp only [take_cons,u,q,↓reduceIte,
          Multiset.filterMap_cons_some _ _ _ e,Multiset.card_cons,ih]

theorem liftKeep_compl (f : X → Option K) (S A : Set K) :
    liftKeep f (Sᶜ ∩ A) = (select f S)ᶜ ∩ liftKeep f A := by
  ext a
  cases h : f a <;> simp [select,liftKeep,h]

namespace Script

def pull (f : X → Option K) : Script K → Script X
  | .stop => .stop
  | .ask S l m r => .ask (select f S) (l.pull f) (m.pull f) (r.pull f)

variable (s : Script K) (f : X → Option K) (x : Multiset X)

theorem run_pull : (s.pull f).run x = ((s.run (x.filterMap f)).pull f) := by
  induction s generalizing x with
  | stop =>
    have u : liftKeep f Set.univ = Set.univ := by ext; simp [liftKeep]
    simp [pull,run,Outcome.pull,u]
  | ask S l m r il im ir =>
    simp only [pull,run,card_select,il,im,ir,filter_select]
    split_ifs <;> simp only [Outcome.pull,Outcome.thenRun,liftKeep_compl,Set.univ_inter]

theorem time_pull : (s.pull f).time x = s.time (x.filterMap f) := by
  simp [time,run_pull,Outcome.pull]

theorem delivered_pull : (s.pull f).delivered x = s.delivered (x.filterMap f) := by
  simp [delivered,run_pull,Outcome.pull]

theorem outside (g : X → Option L) (dis : ∀ a i j, f a = some i → g a = some j → False) :
    ((s.pull f).rest x).filterMap g = x.filterMap g := by
  rw [rest,run_pull,takeSet,Multiset.filterMap_filter]
  congr 1
  funext a
  split
  · rfl
  rename_i h
  cases e : g a with
  | none => rfl
  | some j => exact False.elim (h (fun i hi => (dis a i j hi e).elim))

def read (s : Script K) (g : X → K) := s.pull (some ∘ g)

variable (g : X → K)
theorem time_read : (s.read g).time x = s.time (x.map g) := by
  rw [read,time_pull,Multiset.filterMap_eq_map]

theorem delivered_read : (s.read g).delivered x = s.delivered (x.map g) := by
  rw [read,delivered_pull,Multiset.filterMap_eq_map]

theorem rest_read :
    (s.read g).rest x = takeSet (g ⁻¹' (s.run (x.map g)).keep) x := by
  have e (A : Set K) : liftKeep (some ∘ g) A = g ⁻¹' A := by ext; simp [liftKeep]
  rw [rest,read,run_pull,Multiset.filterMap_eq_map,Outcome.pull,e]

end Script
end
end Aloha.Access
