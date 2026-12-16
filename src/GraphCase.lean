import SlotGraph

/-! Ordinary and special vertices cannot coexist. The constant term
is used only when the corresponding graph has at least one vertex. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} (A : Frame P K t)

def special := ∃ y, A.H t y ∧ ¬Fresh A.H t y
def tag := decide (arity A.H t = 1)
def fixed := if Nonempty A.Player then
    (if A.special then A.n.gs else branch A.n A.tag) else 0
def charges := directed A.edges (fun q => fee (A.rev q) (A.geo q))
def coefficient (q : A.Player) := if A.special then A.n.Gs else baseG A.n A.tag (A.geo q)
def interaction (q r : A.Player) :=
  (A.coefficient q + A.coefficient r)/2 * (A.geo q).s * (A.geo r).s
def crossing := cross A.edges A.org A.interaction / 4

variable {A} {q r : A.Player}

theorem exceptional (v : A.Valid) (q : A.Player) (s : A.special) :
    A.kind q.val = Exterior.special := by
  obtain ⟨y,h,n⟩ := s
  exact (q.property.1.category v).resolve_left (fun g => n (q.property.1.regular v g _ h))

theorem ordinary (q : A.Player) (s : ¬A.special) : A.kind q.val = Exterior.admissible :=
  q.property.2.resolve_right s

theorem player_pair (v : A.Valid) (s : A.special) (q : A.Player) :
    ∃ y d, Single A.H t y ∧ ¬Multiple A.H t y ∧ Earlier A.H t y d ∧
      ¬Delivered A.H t d ∧ A.Common q.val d := by
  obtain ⟨y,h,n⟩ := s
  have g := collision_or_single h (fun w => by
    have := collision_arity.mp w
    have := q.property.1.small
    omega)
  obtain ⟨_,u,d,e,l,a⟩ := q.property.1.compulsory v g n
  exact ⟨y,d,g,u,e,l,a⟩

theorem ordinary_price (s : ¬ A.special) (q : A.Player) :
    A.value q = bill A.n A.tag (A.geo q) / 2 := by
  rw [q.property.1.price,ordinary q s,q.property.1.busy]
  exact congrArg (· / 2) ((A.data q).regular A.n q.property.1.left A.tag)

theorem exceptional_price (v : A.Valid) (s : A.special) (q : A.Player) :
    A.value q = billS A.n (A.geo q) / 2 :=
  (q.property.1.special_price v (exceptional v q s)).1

theorem graph_total (v : A.Valid) :
    (∑ q : A.Player, A.value q) - A.charges ≤ A.fixed + A.crossing := by
  by_cases ne : Nonempty A.Player
  · rw [fixed,if_pos ne]
    by_cases s : A.special
    · have h (q : A.Player) : 0 < billS A.n (A.geo q) := by
        have g : 0 < A.value q := q.property.1
        rw [exceptional_price v s] at g
        linarith
      have g := specialGraph v.2.2.2.verified.basic v.2.2.2.special (sizes v)
        A.org A.rev A.geo (cap_origin v) h
      simpa only [exceptional_price v s,if_pos s,charges,crossing,Graph.cross,interaction,coefficient,
        show (A.n.Gs+A.n.Gs)/2 = A.n.Gs by ring] using g
    have h (q : A.Player) : 0 < bill A.n A.tag (A.geo q) := by
      have g : 0 < A.value q := q.property.1
      rw [ordinary_price s] at g
      linarith
    have g := graphPrice v.2.2.1 v.2.2.2.verified A.tag (sizes v)
      A.org A.rev A.geo (cap_origin v) h
    simpa only [ordinary_price s,if_neg s,charges,crossing,Graph.cross,interaction,coefficient] using g
  let : IsEmpty A.Player := not_nonempty_iff.mp ne
  simp [charges,fixed,crossing,Graph.cross,Graph.directed_eq,ne]

theorem third_bound (v : A.Valid) :
    A.tape.third t A.wn A.n A.z - firstCost A.H t - A.charges ≤ A.fixed + A.crossing :=
  by linarith only [first_charge v,graph_total v]

theorem full_rows [Schedule] (v : A.Valid) (n : A.n = Schedule.row A.a) :
    A.tape.table t A.wn A.z - firstCost A.H t - A.charges ≤
    A.tape.direct t A.wn A.n A.z + A.fixed + A.crossing := by
  rw [A.tape.table_rows t A.wn v.1 v.2.2.1,← n]
  linarith only [third_bound v]

#print axioms graph_total
#print axioms full_rows
end
end Aloha.Frame
