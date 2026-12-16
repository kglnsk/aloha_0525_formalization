import InsertIdentity

/-! Reconstruction in the enlarged history. All three labels are
unpaired through the second delivery, and the remaining label is
still pending. The atoms of the partition need not distinguish labels. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Poisson
variable {K P : Type} [Fintype P]
def restThree (loc : P → K) (c a b : P) :=
  cloud (((univ.erase c).erase a).erase b) loc

theorem three_eq (loc : P → K) {a b c : P} (d : a ≠ c) (e : b ≠ a) (f : b ≠ c) :
    loc c ::ₘ loc a ::ₘ loc b ::ₘ restThree loc c a b = cloud univ loc := by
  rw [restThree,cloud_cons loc (by simp [e,f]),cloud_cons loc (by simp [d]),
    cloud_cons loc (mem_univ c)]

end Poisson
namespace Tape
variable {K P : Type} [Fintype K] [Fintype P] {loc : P → K} {D : Tape K}
  {t i j : ℕ} {a b c : P} {x : Multiset K}

omit [Fintype K] in
theorem three_count (e : loc c ::ₘ loc a ::ₘ loc b ::ₘ x = cloud univ loc) (j : ℕ) :
    arity (D.history loc) j =
      Poisson.count (D.ask j) x + (if loc b ∈ D.ask j then 1 else 0) +
      (if loc a ∈ D.ask j then 1 else 0) + (if loc c ∈ D.ask j then 1 else 0) := by
  rw [← count_history,← e,count_one,count_one,count_one]

theorem inserts.triple (h : D.inserts t i (loc c) (loc a) (loc b) x)
    (e : loc c ::ₘ loc a ::ₘ loc b ::ₘ x = cloud univ loc)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Time.Triple (D.history loc) i a b c := by
  have v := h.1.1.1.must (solo_mem.mp (mem_sdiff.mp h.2.2.2).1).1
  obtain ⟨r,s,z⟩ := h.1.two
  exact triple_of_three (by rw [three_count e,z,if_pos r,if_pos s,if_pos v]) r s v ab ac bc

theorem inserts.fresh (h : D.inserts t i (loc c) (loc a) (loc b) x)
    (e : loc c ::ₘ loc a ::ₘ loc b ::ₘ x = cloud univ loc)
    (m : D.Matches t (cloud univ loc)) (r : Time.Triple (D.history loc) i a b c) :
    ∀ z, D.history loc i z → Fresh (D.history loc) t z := by
  intro z g
  apply fresh_arity.mpr
  intro j u q v
  have y : D.Seen t j := ⟨u,(m.busy_iff u).mpr (collision_arity.mpr v.ge)⟩
  have l : Poisson.count (D.ask j) x ≤ 1 := by
    rw [three_count e] at v
    change loc z ∈ D.ask j at q
    rcases (r.mem z).mp g with rfl|rfl|rfl <;> rw [if_pos q] at v <;> omega
  have ra := D.mem_S.mp h.1.1.2.1 j y l
  have rb := D.mem_S.mp (solo_mem.mp h.1.2).1 j y l
  have rc := D.mem_S.mp (solo_mem.mp (mem_sdiff.mp h.2.2.2).1).1 j y l
  rw [three_count e,if_pos ra,if_pos rb,if_pos rc] at v
  omega

theorem inserts.last (h : D.inserts t i (loc c) (loc a) (loc b) x)
    (e : loc c ::ₘ loc a ::ₘ loc b ::ₘ x = cloud univ loc)
    (m : D.Matches t (cloud univ loc)) (cl : D.Clean (t+1))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : LastOut (D.history loc) i t a b c := by
  have p := h.triple e ab ac bc
  have r : Delivered (D.history loc) t a := by
    by_contra v
    exact h.1.1.2.2 (m.pending_iff.mpr v)
  obtain ⟨j,l,q⟩ := r
  have u : i < j := by
    rcases lt_trichotomy i j with v|rfl|v
    · exact v
    · exact False.elim (((m.clear_iff l q.hit).mpr q) h.1.1.1.1.2)
    exact False.elim (disjoint_left.mp (cl v (h.1.1.1.1.1.trans (Nat.lt_succ_self _))
      ((m.clear_iff l q.hit).mpr q)) q.hit p.left)
  have f : arity (D.history loc) t = 1 := by
    rw [three_count e,if_pos h.2.1,if_neg (h.1.absent cl),if_neg (mem_sdiff.mp h.2.2.2).2,
      h.2.2.1]
  obtain ⟨d,g⟩ := of_one f
  have z : b = d := (g b).mp h.2.1
  subst d
  exact ⟨p,⟨j,⟨a,b,c,p⟩,p.left,p.mid,ab,u,l,q,g,h.fresh e m p⟩,
    m.pending_iff.mp (solo_mem.mp (mem_sdiff.mp h.2.2.2).1).2⟩

#print axioms inserts.last
end Tape
end
end Aloha
