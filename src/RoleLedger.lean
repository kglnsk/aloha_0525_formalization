import RoleAlone

/-! Charge each direct or survivor payment to the label inside the
current query. Each of the four possible roles is unique for that
label, separately for its row. -/
namespace Aloha.Role
open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] {t : ℕ} (a : Role P t → P)
  (E : Role P t → Prop) (f : Role P t → ℝ)

def perLabel (u : P) := ∑ q, if E q ∧ a q = u then f q else 0

theorem per_sum : ∑ u, perLabel a E f u = ∑ q, if E q then f q else 0 := by
  unfold perLabel
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases h : E q <;> simp [h]

theorem per_off {u : P} (g : ∀ q, E q → a q = u → False) : perLabel a E f u = 0 :=
  sum_eq_zero fun q _ => if_neg (fun m => g q m.1 m.2)

theorem per_on {q : Role P t} (h : E q) (g : ∀ r, E r → a r = a q → r = q) :
    perLabel a E f (a q) = f q := by
  rw [perLabel,sum_eq_single_of_mem q (mem_univ _),if_pos ⟨h,rfl⟩]
  exact fun r _ n => if_neg fun m => n (g r m.1 m.2)

theorem per_le {u : P} {c : ℝ} (n : 0 ≤ c)
    (g : ∀ q r, E q → E r → a q = a r → q = r)
    (h : ∀ q, E q → a q = u → f q ≤ c) : perLabel a E f u ≤ c := by
  by_cases d : ∃ q, E q ∧ a q = u
  · obtain ⟨q,e,rfl⟩ := d
    rw [per_on a E f e (fun r b => g r q b e)]
    exact h q e rfl
  exact (per_off a E f (fun q b e => d ⟨q,b,e⟩)).trans_le n

end
end Aloha.Role
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}

variable (A)
def firstAmount := (if arity A.H t = 3 then A.n.C1 + A.n.G1 else A.n.C0 + A.n.G0)/2
def secondAmount (q : Role P t) :=
  (A.data q).charge A.n (decide (arity A.H t = 2)) (A.kind q)
def lastAmount (W : Reference.Word K J I) :=
  if arity A.H t = 1 then Shape.survivorRate (W.newWidth A.w A.B A.z) else solo

def joined := Role.perLabel Role.a A.Together (fun _ => A.firstAmount)
def hitBill := Role.perLabel Role.a A.Separate A.secondAmount
def extraBill := Role.perLabel Role.b A.Excluded (fun _ => delta*Matrix.tauMax)
def aloneBill (W : Reference.Word K J I) := Role.perLabel Role.b A.Alone (fun _ => A.lastAmount W)

def regularBill (W : Reference.Word K J I) (u : P) :=
  A.joined u + A.extraBill u + A.hitBill u + A.aloneBill W u

variable {A}
theorem Together.paid (p : A.Together q) (m : A.tape.Matches t A.z) :
    A.joined q.a = A.firstAmount :=
  Role.per_on _ _ _ p (fun _ h => h.unique m p)

theorem Separate.paid (p : A.Separate q) (m : A.tape.Matches t A.z) :
    A.hitBill q.a = A.secondAmount q :=
  Role.per_on _ _ _ p (fun _ h => h.unique m p)

theorem Excluded.paid (p : A.Excluded q) (v : A.Valid) :
    A.extraBill q.b = delta*Matrix.tauMax :=
  Role.per_on _ _ _ p (fun _ h => h.unique v p)

theorem Alone.paid (p : A.Alone q) (m : A.tape.Matches t A.z) (W : Reference.Word K J I) :
    A.aloneBill W q.b = A.lastAmount W :=
  Role.per_on _ _ _ p (fun _ h => h.unique m p)

#print axioms Alone.paid
#print axioms Together.paid

end
end Aloha.Frame
