import AssetBounds

/-! Reinsertion on the whole survivor set preserves a true prefix.
At a singleton, its inside part lies in the possible singleton set. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Reference.Word
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] {D : Tape K} {i t : ℕ} {k l v : K}
  {W : Reference.Word K J I} {x : Multiset K} {w : K → ℝ}

theorem Represents.pending_true (p : D.Represents t W) (h : D.pending t k) :
    W.TrueWord (k ::ₘ x) ↔ W.Cleared x ∧ (∀ j, Poisson.count (W.success j) x = 1) ∧
      D.collisions t (k ::ₘ x) := by
  have u := D.memU.mpr h
  have a : k ∉ W.idle := fun e => disjoint_left.mp p.region.1 u e
  have b : ∀ j, k ∉ W.success j := fun j e => disjoint_left.mp (p.region.2 j) u e
  simp only [TrueWord,Cleared,count_one,if_neg a,if_neg (b _),p.known,add_zero]

theorem Represents.insert (p : D.Represents t W) (h : D.pending t k)
    (u : W.TrueWord x) : W.TrueWord (k ::ₘ x) := by
  rw [p.pending_true h]
  refine ⟨u.1,u.2.1,?_⟩
  have r := (p.known _).mp u.2.2
  intro j b
  rw [count_one]
  have := r j b
  omega

theorem Represents.move (p : D.Represents t W) (a : D.pending t l) (b : D.pending t v)
    (u : W.TrueWord (l ::ₘ x)) (e : D.collisions t (v ::ₘ x)) :
    W.TrueWord (v ::ₘ x) := by
  obtain ⟨g,f,_⟩ := (p.pending_true a).mp u
  exact (p.pending_true b).mpr ⟨g,f,e⟩

theorem alone.valid (h : D.alone t i k l x) : D.collisions t (k ::ₘ l ::ₘ x) := by
  intro j q
  rw [count_one,count_one]
  by_cases b : Poisson.count (D.ask j) x ≤ 1
  · rw [if_pos (D.mem_S.mp h.1.2.1 j q b),if_pos (D.mem_S.mp (solo_mem.mp h.2).1 j q b)]
    omega
  omega

theorem alone.move (h : D.alone t i k l x) (q : v ∈ D.soloSet t i x)
    (p : D.Represents t W) (u : W.TrueWord (k ::ₘ l ::ₘ x)) : W.TrueWord (k ::ₘ v ::ₘ x) := by
  have g : D.alone t i k v x := ⟨h.1,q⟩
  have f := g.valid
  rw [Multiset.cons_swap] at u f ⊢
  exact p.move h.pending g.pending u f

theorem alone.width (h : D.alone t i k l x) (p : D.Represents t W) (wn : 0 ≤ w)
    (c : D.Clean (t+1)) (e : Poisson.count (D.ask t) x = 0) (b : l ∈ D.ask t) :
    len w (D.soloSet t i x ∩ D.ask t) ≤ W.newWidth w (D.ask t) (k ::ₘ l ::ₘ x) := by
  have f : before (D.ask t) (k ::ₘ l ::ₘ x) = k ::ₘ x := by
    have r : x.filter (· ∉ D.ask t) = x := Multiset.filter_eq_self.mpr
      (Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp e))
    simp [before,b,h.absent c,r]
  rw [W.width_eq,len_part,f]
  apply len_le wn
  intro v g
  obtain ⟨a,u⟩ := mem_inter.mp g
  refine mem_inter.mpr ⟨?_,u⟩
  rw [Window.memE,window_open,add_comm,Multiset.singleton_add,Multiset.cons_swap,p.known]
  exact (show D.alone t i k v x from ⟨h.1,a⟩).valid

theorem Represents.solo_density (p : D.Represents t W) (a : D.anchor t i k x)
    (u : ∃ l ∈ D.soloSet t i x, W.TrueWord (k ::ₘ l ::ₘ x)) :
    ∀ l ∈ D.soloSet t i x, W.TrueWord (k ::ₘ l ::ₘ x) := by
  obtain ⟨b,h,g⟩ := u
  exact fun _ q => (show D.alone t i k b x from ⟨a,h⟩).move q p g

#print axioms Represents.solo_density
#print axioms alone.width
end
end Aloha.Tape
