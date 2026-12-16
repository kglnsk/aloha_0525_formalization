import RealHistory

/-! The two-point Mecke kernel at a labelled true prefix detects
exactly the orders alive in the complete history. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

variable {K P : Type} (D : Tape K) {i j t : ℕ} {a b : P} {k l : K} {x y z : Multiset K}

theorem seen_count (u : D.Seen t j) (y x : Multiset K) :
    (D.journal t y).background x j = Poisson.count (D.ask j) (y+x) := by
  rw [journal_count,if_pos u]

theorem origin_two (u : D.Seen t i) (e : y + (k ::ₘ l ::ₘ x) = z)
    (a : k ∈ D.ask i) (b : l ∈ D.ask i) :
    (D.journal t y).background x i = 0 ↔ Poisson.count (D.ask i) z = 2 := by
  rw [seen_count D u,← e,count_add,count_add,count_one,count_one,if_pos a,if_pos b]
  omega

theorem journal_tracked (e : y + (k ::ₘ l ::ₘ x) = z) :
    (D.journal t y).tracked i k l x ↔
      D.Seen t i ∧ k ∈ D.ask i ∧ l ∈ D.ask i ∧ Poisson.count (D.ask i) z = 2 ∧
      (∀ j, j < i → D.Seen t j → k ∈ D.ask j → Poisson.count (D.ask j) z ≠ 2) ∧
      (∀ j, i < j → D.Seen t j → Poisson.count (D.ask j) z = 2 →
        (k ∈ D.ask j ↔ l ∈ D.ask j)) := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨q,r,s⟩ := (h i u).2.1 rfl
    obtain ⟨v,a⟩ := (D.journal_mem _ _ _ _).mp r
    have b := ((D.journal_mem _ _ _ _).mp s).2
    refine ⟨v,a,b,(D.origin_two v e a b).mp q,?_,?_⟩
    · intro j f g p
      have c := (h j g.1.le).1 f ((D.journal_mem _ _ _ _).mpr ⟨g,p⟩)
      rwa [seen_count D g,e] at c
    intro j f g p
    have c := (h j g.1.le).2.2 f
    rw [seen_count D g,e] at c
    simpa only [D.journal_mem,g,true_and] using c p
  rintro ⟨v,a,b,p,r,s⟩
  refine ⟨v.1.le,fun j _ => ⟨?_,?_,?_⟩⟩
  · intro l k
    obtain ⟨g,h⟩ := (D.journal_mem _ _ _ _).mp k
    rw [seen_count D g,e]
    exact r _ l g h
  · rintro rfl
    exact ⟨(D.origin_two v e a b).mpr p,(D.journal_mem _ _ _ _).mpr ⟨v,a⟩,
      (D.journal_mem _ _ _ _).mpr ⟨v,b⟩⟩
  intro l
  by_cases g : D.Seen t j
  · rw [seen_count D g,e]
    simpa only [D.journal_mem,g,true_and] using s _ l g
  simp [D.journal_mem,g]

variable [Fintype P] {loc : P → K} {D}

theorem Matches.tracked (m : D.Matches t (cloud univ loc)) (u : D.pending t (loc a))
    (v : D.pending t (loc b)) (ab : a ≠ b)
    (e : y + (loc a ::ₘ loc b ::ₘ x) = cloud univ loc) :
    (D.journal t y).tracked i (loc a) (loc b) x ↔ Live (D.history loc) t i a b := by
  rw [D.journal_tracked e]
  simp only [D.count_history]
  constructor
  · rintro ⟨q,r,s,p,f,g⟩
    refine ⟨q.1,⟨pair_of_two p r s ab,?_⟩,?_⟩
    · intro j d l z
      exact f j l (m.seen_of_pair (l.trans q.1) z) z.left z.arity
    intro j l w
    apply (m.active_count w u v).mpr
    intro h
    exact g j l ⟨w,(m.busy_iff w).mpr (collision_arity.mpr h.ge)⟩ h
  intro h
  have p := h.start.1
  refine ⟨m.seen_of_pair h.lt p,p.left,p.right,p.arity,?_,?_⟩
  · exact fun j l _ k => fresh_arity.mp h.start.2 j l k
  exact fun j l w => (m.active_count w.1 u v).mp (h.kept l w.1)

theorem Matches.tracked_iff (m : D.Matches t (cloud univ loc)) (c : D.Clean t)
    (ab : a ≠ b) (e : y + (loc a ::ₘ loc b ::ₘ x) = cloud univ loc) :
    (D.pending t (loc a) ∧ D.pending t (loc b) ∧
      (D.journal t y).tracked i (loc a) (loc b) x) ↔ Live (D.history loc) t i a b := by
  refine ⟨fun ⟨u,v,p⟩ => (m.tracked u v ab e).mp p,fun h => ?_⟩
  obtain ⟨u,v⟩ := m.live_pending c h
  exact ⟨u,v,(m.tracked u v ab e).mpr h⟩

#print axioms Matches.tracked_iff
end
end Aloha.Tape
