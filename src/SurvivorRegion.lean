import PairBalance
import DeliveryTimes

/-! Delete the delivered partner k and the survivor l. Both must hit
every collision with at most one remaining participant. The first
empty collision determines the origin. Past deliveries remove locations
from the survivor's support but keep k in the original history. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] (D : Tape K) (t i : ℕ)

def origin (x : Multiset K) :=
  D.Seen t i ∧ Poisson.count (D.ask i) x = 0 ∧
    ∀ j, j < i → D.Seen t j → Poisson.count (D.ask j) x ≠ 0

def soloSet (x : Multiset K) := (D.rect t i x).S ∩ D.U t

def anchor (k : K) (x : Multiset K) :=
  D.origin t i x ∧ k ∈ (D.rect t i x).S ∧ ¬D.pending t k

def alone (k l : K) (x : Multiset K) :=
  D.anchor t i k x ∧ l ∈ D.soloSet t i x

variable {D t i} {x : Multiset K} {k l : K}

theorem solo_mem :
    l ∈ D.soloSet t i x ↔ l ∈ (D.rect t i x).S ∧ D.pending t l := by
  rw [soloSet,mem_inter,memU]

theorem origin.must (p : D.origin t i x) (h : k ∈ (D.rect t i x).S) : k ∈ D.ask i :=
  D.mem_S.mp h i p.1 (by rw [p.2.1]; omega)

theorem alone.two (p : D.alone t i k l x) : onlyTwo (D.ask i) k l x :=
  ⟨p.1.1.must p.1.2.1,p.1.1.must (solo_mem.mp p.2).1,p.1.1.2.1⟩

theorem alone.pending (p : D.alone t i k l x) : D.pending t l :=
  (solo_mem.mp p.2).2

theorem alone.absent (p : D.alone t i k l x) (c : D.Clean (t+1)) : k ∉ D.ask t :=
  fun h => p.1.2.2 (c.queried h (by omega))

theorem origin.active (p : D.origin t i x) (a : k ∈ D.soloSet t i x)
    (b : l ∈ D.soloSet t i x) : D.active t i k l x := by
  obtain ⟨r,g⟩ := solo_mem.mp a
  obtain ⟨s,h⟩ := solo_mem.mp b
  apply (D.active_iff _ _ _ _ _).mpr
  refine ⟨g,h,p.1,p.must r,p.must s,?_,?_,?_⟩
  · rw [count_one,count_one,if_pos (p.must r),if_pos (p.must s),p.2.1]
  · intro j u q e
    rw [count_one,count_one,if_pos e]
    by_cases v : Poisson.count (D.ask j) x ≤ 1
    · rw [if_pos (D.mem_S.mp s _ q v)]
      have := p.2.2 _ u q
      omega
    omega
  intro j _ q e
  rw [count_one,count_one] at e
  by_cases v : Poisson.count (D.ask j) x ≤ 1
  · exact iff_of_true (D.mem_S.mp r j q v) (D.mem_S.mp s j q v)
  split_ifs at e <;> first | omega | tauto

theorem active.origin (a : D.active t i k l x)
    (m : D.Matches t (k ::ₘ l ::ₘ x)) (e : k ∈ (D.rect t i x).S) : D.origin t i x := by
  obtain ⟨_,_,p,_,_,_,f,_⟩ := (D.active_iff _ _ _ _ _).mp a
  refine ⟨p,a.two.2.2,?_⟩
  intro j u q b
  have v : Poisson.count (D.ask j) x ≤ 1 := by omega
  have r := D.mem_S.mp e _ q v
  have s := D.mem_S.mp (a.rectangles m).2 _ q v
  apply f j u q r
  rw [count_one,count_one,if_pos r,if_pos s,b]

omit [Fintype K] in
theorem origin_next (u : i < t) :
    D.origin (t+1) i x ↔ D.origin t i x := by
  simp only [origin,Seen,u,Nat.lt_succ_of_lt u,true_and]
  exact ⟨fun ⟨q,e,r⟩ => ⟨q,e,fun j g h => r j g ⟨Nat.lt_succ_of_lt h.1,h.2⟩⟩,
    fun ⟨q,e,r⟩ => ⟨q,e,fun j g h => r j g ⟨g.trans u,h.2⟩⟩⟩

theorem alone_new (c : D.Clean (t+1)) : ¬ D.alone (t+1) t k l x := by
  intro p
  have g := c.queried p.two.1 (Nat.lt_succ_self _)
  exact p.1.2.2 (pending.step.mpr ⟨g,fun h => False.elim (h p.1.1.1.2)⟩)

theorem creates_new (u : i < t) (m : D.Matches (t+1) (k ::ₘ l ::ₘ x))
    (p : D.pending t k) :
    D.alone (t+1) i k l x ↔ D.creates t i k l x := by
  constructor
  · intro h
    have q := (origin_next u).mp h.1.1
    have r := (D.S_next.mp h.1.2.1).1
    obtain ⟨s,v⟩ := solo_mem.mp h.2
    have n : ¬D.busy t ∧ k ∈ D.ask t := by
      have := h.1.2.2
      rw [pending.step] at this
      tauto
    have w := (pending.step.mp v).2 n.1
    have a := q.active (solo_mem.mpr ⟨r,p⟩)
      (solo_mem.mpr ⟨(D.S_next.mp s).1,v.mono (by omega)⟩)
    have z := (Matches.succ.mp m).2
    rw [count_one,count_one,if_pos n.2,if_neg w] at z
    exact ⟨a,r,n.2,w,by have := mt z.mpr n.1; omega⟩
  rintro ⟨a,r,g,w,e⟩
  have n : ¬D.busy t := by
    rw [(Matches.succ.mp m).2,count_one,count_one,if_pos g,if_neg w,e]
    decide
  have s := (a.rectangles (Matches.succ.mp m).1).2
  exact ⟨⟨(origin_next u).mpr (a.origin (Matches.succ.mp m).1 r),
    D.S_next.mpr ⟨r,fun h => False.elim (n h)⟩,fun h => (pending.step.mp h).2 n g⟩,
    solo_mem.mpr ⟨D.S_next.mpr ⟨s,fun h => False.elim (n h)⟩,
      pending.step.mpr ⟨a.2.1,fun _ => w⟩⟩⟩

theorem alone_old (u : i < t) (m : D.Matches (t+1) (k ::ₘ l ::ₘ x))
    (c : D.Clean (t+1)) (n : ¬D.pending t k) :
    D.alone (t+1) i k l x ↔ D.alone t i k l x ∧
      (l ∉ D.ask t ∨ 2 ≤ Poisson.count (D.ask t) x) := by
  have a : k ∉ D.ask t := fun p => n (c.queried p (by omega))
  have g := (Matches.succ.mp m).2
  rw [count_one,count_one,if_neg a] at g
  simp only [alone,anchor,origin_next u,solo_mem,D.S_next,pending.step,n,not_false_eq_true,
    false_and,and_true]
  by_cases r : 2 ≤ Poisson.count (D.ask t) x
  · have h : D.busy t := g.mpr (by omega)
    simp [r,h,show ¬Poisson.count (D.ask t) x ≤ 1 by omega]
  have z : Poisson.count (D.ask t) x ≤ 1 := by omega
  by_cases b : D.busy t
  · have h : l ∈ D.ask t := by
      by_contra v
      rw [if_neg v] at g
      have := g.mp b
      omega
    simp [r,a,z,b,h]
  simp [r,b,and_assoc]

#print axioms creates_new
#print axioms alone_old
end
end Aloha.Tape
