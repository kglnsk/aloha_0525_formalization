import Protocol

/-! A finite stopped experiment. An instruction tests membership for
each undelivered packet. A leaf may stop with an arbitrary residual.
The run records exactly the time, the deliveries and the subset still
eligible for later attempts. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

inductive Script (K : Type) where
  | stop
  | ask (S : Set K) (idle success collision : Script K)

structure Outcome (K : Type) where
  slots : ℕ
  wins : ℕ
  keep : Set K

def Outcome.thenRun (a b : Outcome K) : Outcome K :=
  ⟨a.slots + b.slots, a.wins + b.wins, a.keep ∩ b.keep⟩

def takeSet (S : Set K) (x : Multiset K) := x.filter (· ∈ S)

theorem filter_agree {p q : K → Prop} {d : DecidablePred p} {e : DecidablePred q}
    {x : Multiset K} (h : ∀ i, p i ↔ q i) :
    @Multiset.filter K p d x = @Multiset.filter K q e x :=
  @Multiset.filter_congr K p q d e x (fun i _ => h i)

theorem take_take (S A : Set K) (x : Multiset K) :
    takeSet S (takeSet A x) = takeSet (A ∩ S) x := by
  rw [takeSet,takeSet,takeSet,Multiset.filter_filter]
  exact filter_agree fun _ => and_comm

@[simp] theorem take_all (x : Multiset K) : takeSet Set.univ x = x := by simp [takeSet]

theorem take_cards (S : Set K) (x : Multiset K) :
    (takeSet S x).card + (takeSet Sᶜ x).card = x.card := by
  rw [← Multiset.card_add]
  apply congrArg Multiset.card
  refine Eq.trans ?_ (Multiset.filter_add_not (· ∈ S) x)
  apply congrArg₂ (· + ·) <;> exact filter_agree fun _ => Iff.rfl

namespace Script

def run : Script K → Multiset K → Outcome K
  | .stop, _ => ⟨0,0,Set.univ⟩
  | .ask S l m r, x =>
    let k := (takeSet S x).card
    if k = 0 then Outcome.thenRun ⟨1,0,Sᶜ⟩ (l.run (takeSet Sᶜ x))
    else if k = 1 then Outcome.thenRun ⟨1,1,Sᶜ⟩ (m.run (takeSet Sᶜ x))
    else Outcome.thenRun ⟨1,0,Set.univ⟩ (r.run x)

def depth : Script K → ℕ
  | .stop => 0
  | .ask _ l m r => max (max l.depth m.depth) r.depth + 1

def rest (s : Script K) (x : Multiset K) := takeSet (s.run x).keep x
def time (s : Script K) (x : Multiset K) : ℝ := (s.run x).slots
def delivered (s : Script K) (x : Multiset K) : ℝ := (s.run x).wins

variable (s t : Script K) (x : Multiset K)

theorem bounds : (s.run x).wins ≤ (s.run x).slots ∧ (s.run x).slots ≤ s.depth ∧
    (s.run x).wins + (s.rest x).card = x.card := by
  unfold rest
  induction s generalizing x with
  | stop => simp [run,depth]
  | ask S l m r il im ir =>
    have h := take_cards S x
    simp only [run,Outcome.thenRun,depth]
    split_ifs <;> dsimp only
    · rw [← take_take]
      have g := il (takeSet Sᶜ x)
      omega
    · rw [← take_take]
      have g := im (takeSet Sᶜ x)
      omega
    · rw [Set.univ_inter]
      have g := ir x
      omega

theorem balance : s.delivered x + (s.rest x).card = x.card := by
  unfold delivered; exact_mod_cast (s.bounds x).2.2

theorem count_le : s.delivered x ≤ x.card :=
  le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (s.balance x).le

theorem wins_le : s.delivered x ≤ s.time x :=
  Nat.cast_le.mpr (s.bounds x).1

theorem time_le : s.time x ≤ s.depth := Nat.cast_le.mpr (s.bounds x).2.1

theorem time_nn : 0 ≤ s.time x := Nat.cast_nonneg _
theorem wins_nn : 0 ≤ s.delivered x := Nat.cast_nonneg _

theorem time_bdd : Bdd s.time := ⟨s.depth,by positivity,fun y => by
  rw [abs_of_nonneg (s.time_nn y)]; exact s.time_le y⟩

theorem wins_bdd : Bdd s.delivered := ⟨s.depth,by positivity,fun y => by
  rw [abs_of_nonneg (s.wins_nn y)]; exact (s.wins_le y).trans (s.time_le y)⟩

/-- Concatenation uses the residual, without requiring that it be known. -/
def seq : Script K → Script K → Script K
  | .stop, b => b
  | .ask S l m r, b => .ask S (l.seq b) (m.seq b) (r.seq b)

theorem run_seq :
    (s.seq t).run x = (s.run x).thenRun (t.run (s.rest x)) := by
  unfold rest
  induction s generalizing x with
  | stop => simp [seq,run,Outcome.thenRun]
  | ask S l m r il im ir =>
    simp only [seq,run,il,im,ir]
    split_ifs <;> simp only [Outcome.thenRun, take_take, Set.univ_inter, Set.inter_assoc, add_assoc]

theorem time_seq : (s.seq t).time x = s.time x + t.time (s.rest x) := by
  simp [time,run_seq,Outcome.thenRun]

theorem delivered_seq : (s.seq t).delivered x = s.delivered x + t.delivered (s.rest x) := by
  simp [delivered,run_seq,Outcome.thenRun]

theorem rest_seq : (s.seq t).rest x = t.rest (s.rest x) := by
  simp [rest,run_seq,Outcome.thenRun,take_take]

end Script
end
end Aloha.Access
