import ArrowTicket

/-! Disintegration of the directed sum. Group all directions using the
same new position and the same discarded label. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}

variable (A)

def batch (d : P) (u : K) := univ.filter (fun g : A.Arrow =>
  u ∈ g.targetSet ∧ (g.ticket u).d = d)

def outflow (d : P) (u : K) := ∑ g ∈ A.batch d u, g.factor/g.denom
def batchValue (d : P) (u : K) := ∑ g ∈ A.batch d u, amount g.units
def tickets (d : P) (u : K) := (A.batch d u).image (fun g => g.ticket u)

variable {A} {g : A.Arrow} {d : P} {u : K}

theorem mem_batch : g ∈ A.batch d u ↔ u ∈ g.targetSet ∧ (g.ticket u).d = d := by
  simp [batch]

theorem outflow_nn (A : Frame P K t) (d : P) (u : K) : 0 ≤ A.outflow d u :=
  sum_nonneg fun g _ => div_nonneg g.factor_nn g.denom_pos.le

theorem batchValue_nn (A : Frame P K t) (d : P) (u : K) : 0 ≤ A.batchValue d u :=
  sum_nonneg fun _ _ => amount_zero.ge.trans (amount_mono (Nat.zero_le _))

theorem ticket_sum (a : A.Valid) {C : Scene P} (l : C.old t d = A.H) (r : C.vertex t d = A.present)
    (u : K) : (∑ q ∈ A.tickets d u, amount (Time.price C q)) = A.batchValue d u := by
  rw [tickets,sum_image (Arrow.ticket_inj a u).injOn]
  exact sum_congr rfl fun g m => congrArg amount (g.ticket_price (mem_batch.mp m).2 l r)

theorem ticket_index {q : Ticket P} (h : q ∈ A.tickets d u) : q.s = t ∧ q.d = d := by
  obtain ⟨g,m,rfl⟩ := mem_image.mp h
  exact ⟨rfl,(mem_batch.mp m).2⟩

theorem sum_outflow (A : Frame P K t) (u : K) :
    (∑ d, A.outflow d u) = ∑ g : A.Arrow, if u ∈ g.targetSet then g.factor/g.denom else 0 := by
  simp only [outflow,batch,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases b : u ∈ g.targetSet <;> simp [b]

theorem outgoing (a : A.Valid) :
    A.charges = ∑ d, ∑ u, A.w u * A.outflow d u := by
  rw [← sum_arrows,sum_comm (s:=univ) (t:=univ) (f:=fun d u => A.w u * A.outflow d u)]
  simp_rw [← mul_sum,sum_outflow,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u (g : A.Arrow) =>
    A.w u * (if u ∈ g.targetSet then g.factor/g.denom else 0))]
  apply sum_congr rfl
  intro g _
  rw [g.cost_eq,← g.target_len a,len,sum_mul]
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

#print axioms ticket_sum
#print axioms outgoing
end
end Aloha.Frame
