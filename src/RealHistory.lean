import Occupants

/-! The participants in every chronological slot are the labels
whose locations belong to its query. Freeness and delivery are
therefore properties of the actual prefix. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

variable {K P : Type} [Fintype P] (D : Tape K) (loc : P → K)
  {i j t : ℕ} {a b : P} {x : Multiset K}

theorem count_history (i : ℕ) :
    Poisson.count (D.ask i) (cloud univ loc) = arity (D.history loc) i := by
  rw [cloud_count,arity,people]
  congr 1
  ext
  simp [history]

variable {D loc}

theorem Matches.busy_iff (m : D.Matches t (cloud univ loc)) (l : i < t) :
    D.busy i ↔ Collision (D.history loc) i :=
  (m i l).trans (by rw [collision_arity,count_history])

theorem Matches.seen_of_pair (m : D.Matches t (cloud univ loc)) (l : i < t)
    (p : Time.Pair (D.history loc) i a b) : D.Seen t i :=
  ⟨l,(m.busy_iff l).mpr p.collision⟩

theorem Matches.clear_iff (m : D.Matches t (cloud univ loc)) (l : i < t)
    (p : D.history loc i a) :
    ¬D.busy i ↔ Single (D.history loc) i a := by
  rw [m.busy_iff l]
  refine ⟨collision_or_single p,?_⟩
  intro u h
  have := collision_arity.mp h
  rw [u.arity] at this
  omega

theorem Matches.pending_iff (m : D.Matches t (cloud univ loc)) :
    D.pending t (loc a) ↔ ¬Delivered (D.history loc) t a := by
  constructor
  · rintro p ⟨i,l,q⟩
    exact p i l ((m.clear_iff l q.hit).mpr q) q.hit
  exact fun p i l n q => p ⟨i,l,(m.clear_iff l q).mp n⟩

theorem Matches.legal (m : D.Matches t (cloud univ loc)) (c : D.Clean t)
    (endq : ∀ i, t ≤ i → D.ask i = ∅) : Legal (D.history loc) := by
  intro j a q i l h
  by_cases u : i < t
  · exact disjoint_left.mp (c l u ((m.clear_iff (l.trans u) q.hit).mpr q)) q.hit h
  exact notMem_empty _ (endq i (le_of_not_gt u) ▸ (show loc a ∈ D.ask i from h))

theorem Matches.live_pending (m : D.Matches t (cloud univ loc)) (c : D.Clean t)
    (p : Live (D.history loc) t i a b) : D.pending t (loc a) ∧ D.pending t (loc b) := by
  have e := p.start.1.ne
  have z : D.busy i := (m.seen_of_pair p.lt p.start.1).2
  constructor
  · intro j l n h
    rcases lt_trichotomy j i with u|rfl|u
    · exact disjoint_left.mp (c u p.lt n) h p.start.1.left
    · exact n z
    have q := (m.clear_iff l (a:=a) h).mp n
    exact p.kept u l ⟨by rw [q,q]; grind,a,a,fun x g => .inl ((q x).mp g)⟩
  intro j l n h
  rcases lt_trichotomy j i with u|rfl|u
  · exact disjoint_left.mp (c u p.lt n) h p.start.1.right
  · exact n z
  have q := (m.clear_iff l (a:=b) h).mp n
  exact p.kept u l (Cuts.flip ⟨by rw [q,q]; grind,b,b,fun x g => .inl ((q x).mp g)⟩)

theorem Matches.active_count (m : D.Matches t (cloud univ loc)) (l : j < t)
    (p : D.pending t (loc a)) (q : D.pending t (loc b)) :
    ¬ Cuts (D.history loc) j a b ↔
      (arity (D.history loc) j = 2 → (D.history loc j a ↔ D.history loc j b)) := by
  constructor
  · intro u e
    exact of_not_not fun h => u ((cuts_pair e).mpr h)
  intro k u
  have z : D.busy j := by
    by_contra v
    have ha : ¬ D.history loc j a := p _ l v
    have hb : ¬ D.history loc j b := q _ l v
    exact ha (u.1.mpr hb)
  have e := le_antisymm u.small (collision_arity.mp ((m.busy_iff l).mp z))
  exact (cuts_pair e).mp u (k e)

#print axioms Matches.legal
end
end Aloha.Tape
