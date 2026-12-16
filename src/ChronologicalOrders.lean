import CutOrders

/-! Labelled and unlabelled readings of the same ledger. A debit
requires an active order. A table payment can also lie on an extension
of the original rectangle, so the two filters are kept distinct. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Reference.Word
open scoped Classical
noncomputable section

variable {K P : Type} [Fintype K] (D : Tape K) (t i : ℕ) {w : K → ℝ} (wn : 0 ≤ w)

def prior (x : Multiset K) := D.journal t (before (D.U t) x)
def restOf (x : Multiset K) := after (D.U t) x
def rect (x : Multiset K) := (D.prior t x).box i (D.restOf t x)
def active (k l : K) (x : Multiset K) :=
  D.pending t k ∧ D.pending t l ∧ (D.prior t x).tracked i k l (D.restOf t x)
def orderLoss (w : K → ℝ) (k l : K) (x : Multiset K) :=
  (D.prior t x).debit (D.ask t) i (part w (D.U t)) k l (D.restOf t x)
def invoice [Schedule] (k l : K) (x : Multiset K) :=
  if len (part w (D.U t)) (D.ask t) = 0 then 0 else
    (D.prior t x).bill (D.ask t) i (part_nn wn (D.U t))
      (Schedule.row (len (part w (D.U t)) (D.ask t))) k l (D.restOf t x)

theorem prior_count (x : Multiset K) (j : ℕ) :
    (D.prior t x).background (D.restOf t x) j =
      if D.Seen t j then Poisson.count (D.ask j) x else 2 := by
  rw [prior,restOf,journal_count,split_hidden]

theorem restore_others {k l : K} {x : Multiset K} :
    before (D.U t) x + (k ::ₘ l ::ₘ D.restOf t x) = k ::ₘ l ::ₘ x := by
  rw [Multiset.add_cons,Multiset.add_cons,restOf,split_hidden]

theorem active_iff (k l : K) (x : Multiset K) :
    D.active t i k l x ↔
      D.pending t k ∧ D.pending t l ∧ D.Seen t i ∧ k ∈ D.ask i ∧ l ∈ D.ask i ∧
      Poisson.count (D.ask i) (k ::ₘ l ::ₘ x) = 2 ∧
      (∀ j, j < i → D.Seen t j → k ∈ D.ask j →
        Poisson.count (D.ask j) (k ::ₘ l ::ₘ x) ≠ 2) ∧
      (∀ j, i < j → D.Seen t j → Poisson.count (D.ask j) (k ::ₘ l ::ₘ x) = 2 →
        (k ∈ D.ask j ↔ l ∈ D.ask j)) := by
  rw [active,prior,D.journal_tracked (D.restore_others t)]

theorem loss_orders (w : K → ℝ) (z : Multiset K) :
    D.lossAt t w i z = pairs (fun k l x =>
      if D.active t i k l x then D.orderLoss t i w k l x else 0) z := by
  unfold lossAt Log.loss
  rw [hidden_pairs]
  apply congrArg (fun g => pairs g z)
  funext k l x
  by_cases a : D.pending t k <;> by_cases b : D.pending t l <;>
    simp [active,prior,orderLoss,restOf,D.memU,a,b]

theorem payment_orders [Schedule] (z : Multiset K) :
    D.paymentAt t wn i z = pairs (fun k l x =>
      if D.pending t k ∧ D.pending t l then D.invoice t i wn k l x else 0) z := by
  by_cases e : len (part w (D.U t)) (D.ask t) = 0
  · have g : pick (fun (_ : K) _ => (0:ℝ)) = (fun _ => 0) := by
      funext y
      rw [pick_constant,mul_zero]
    simp [paymentAt,Reference.Word.hidden,e,invoice,pairs,g]
  simp only [paymentAt,if_neg e,Log.payment]
  rw [hidden_pairs]
  simp only [invoice,if_neg e,prior,restOf,D.memU]

variable [Fintype P] {loc : P → K} {D t i} {a b : P}

theorem Matches.active (m : D.Matches t (cloud univ loc)) (c : D.Clean t) (ab : a ≠ b) :
    D.active t i (loc a) (loc b) (others loc a b) ↔ Live (D.history loc) t i a b :=
  m.tracked_iff c ab ((D.restore_others t).trans (others_eq loc ab))

theorem Matches.loss (m : D.Matches t (cloud univ loc)) (c : D.Clean t)
    (w : K → ℝ) (i : ℕ) :
    D.lossAt t w i (cloud univ loc) =
      ∑ a, ∑ b ∈ univ.erase a, if Live (D.history loc) t i a b then
        D.orderLoss t i w (loc a) (loc b) (others loc a b) else 0 := by
  rw [loss_orders,pair_cloud]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ h => by
    rw [m.active c (mem_erase.mp h).1.symm]

theorem Matches.payment [Schedule] (m : D.Matches t (cloud univ loc)) (i : ℕ) :
    D.paymentAt t wn i (cloud univ loc) =
      ∑ a, ∑ b ∈ univ.erase a,
        if ¬Delivered (D.history loc) t a ∧ ¬Delivered (D.history loc) t b then
          D.invoice t i wn (loc a) (loc b) (others loc a b) else 0 := by
  rw [payment_orders,pair_cloud]
  simp only [m.pending_iff]

#print axioms Matches.loss
#print axioms Matches.payment
end
end Aloha.Tape

namespace Aloha.Tape.Represents
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section
variable {K P J I : Type} [Fintype K] [Fintype P]
  {D : Tape K} {t : ℕ} {W : Reference.Word K J I} {loc : P → K}

theorem debits (p : D.Represents t W) (u : W.TrueWord (cloud univ loc)) (w : K → ℝ) :
    D.debit t w (cloud univ loc) =
      ∑ i ∈ range t, ∑ a, ∑ b ∈ univ.erase a, if Live (D.history loc) t i a b then
        D.orderLoss t i w (loc a) (loc b) (others loc a b) else 0 :=
  sum_congr rfl fun _ _ => (p.sound _ u).loss p.clean w _

theorem invoices [Schedule] (p : D.Represents t W) (u : W.TrueWord (cloud univ loc))
    {w : K → ℝ} (wn : 0 ≤ w) :
    D.table t wn (cloud univ loc) =
      ∑ i ∈ range t, ∑ a, ∑ b ∈ univ.erase a,
        if ¬Delivered (D.history loc) t a ∧ ¬Delivered (D.history loc) t b then
          D.invoice t i wn (loc a) (loc b) (others loc a b) else 0 :=
  sum_congr rfl fun _ _ => (p.sound _ u).payment wn _

#print axioms debits
#print axioms invoices
end
end Aloha.Tape.Represents
