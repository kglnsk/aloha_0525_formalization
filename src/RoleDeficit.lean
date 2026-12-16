import RoleWidth

/-! Seen from a reversible hit, the deficient slots are precisely
the one-exterior queries whose outside label is not the mate. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (m : A.tape.Matches t A.z) (c : A.tape.covered t z)
include s m c

theorem shared_E (p : A.tape.Catalog t W) (f : A.H t u) :
    A.shared u ((W.window z).E ∩ A.B) := by
  refine ⟨inter_subset_right,?_⟩
  intro i l d g k b
  have n : ¬A.H t d := fun v => s.no_pair m c f v ⟨i,l,g⟩
  have h := s.exact_old m l g f n
  exact (p.memE.mp (mem_inter.mp b).1).2 i h.1.1 h.2

omit [Fintype K] in
theorem shared_inside (f : A.H t u) (n : ¬Multiple A.H t u) (a : Earlier A.H t u d) :
    A.shared u (A.tape.insideSet t z (A.loc d)) := by
  refine ⟨A.tape.inside_sub _ _ _,?_⟩
  intro i l e g k b
  have eq : d = e := by_contra fun neq => n ⟨d,e,a,⟨i,l,g⟩,neq⟩
  subst e
  have y : ¬A.H t d := fun v => s.no_pair m c f v a
  exact (Tape.mem_inside.mp b).2 i (s.exact_old m l g f y)

end Parts

namespace Separate
variable (a : A.Separate q) (w : A.Valid) (s : A.Parts z x)
include a s

theorem old_count (i : ℕ) :
    Poisson.count (A.tape.ask i) z =
      Poisson.count (A.tape.ask i \ A.B) (A.rest q) + if A.H i q.b then 1 else 0 := by
  have b : A.loc q.a ∉ A.tape.ask i \ A.B := fun h => (mem_sdiff.mp h).2 a.hits.1
  have e : A.loc q.a ::ₘ A.loc q.b ::ₘ A.rest q = A.z := others_eq _ a.1
  rw [← s.outer,← e,count_one,count_one,if_neg b,add_zero]
  simp [mem_sdiff,show A.loc q.b ∉ A.B from a.hits.2,Tape.history]

theorem deficit_group (g : A.deficit q i) : ∃ k,
    A.tape.shortOf t z i k ∧ k ≠ A.loc q.b := by
  obtain ⟨_,u,_,n⟩ := g.shape a.2.1.2.2.2
  have b : ¬A.H i q.b := n
  have r : Poisson.count (A.tape.ask i) z = 1 := by rw [a.old_count s i,u,if_neg b]
  obtain ⟨k,f⟩ := Tape.solo_query s.out g.1 r
  exact ⟨k,f,fun l => n (l ▸ (mem_sdiff.mp f.1.2.2.1).1)⟩

include w
theorem other_deficit {k : K} (g : A.tape.shortOf t z i k) (e : k ≠ A.loc q.b) :
    A.deficit q i := by
  have b : ¬A.H i q.b := by
    intro f
    have d : A.tape.sole t z i (A.loc q.b) :=
      ⟨g.1.1,s.not_now a.hits.2,mem_sdiff.mpr ⟨f,a.hits.2⟩,g.1.2.2.2⟩
    exact e (g.1.unique d)
  have f : 2 ≤ arity A.H i := collision_arity.mp ((w.2.1.busy_iff g.1.1.1).mp g.1.1.2)
  have l := A.role_count a.1 i
  rw [if_neg b,add_zero] at l
  refine ⟨g.1.1,?_,?_⟩
  · by_contra h
    have p : A.H i q.a := by_contra fun u => by rw [if_neg u] at l; omega
    rw [if_pos p] at l
    obtain ⟨d,r⟩ := (pair_here p).mp (by omega)
    exact b ((a.root.only w.2.1 g.1.1.1 r).symm ▸ r.right)
  have cnt := (a.old_count s i).symm.trans g.2
  rw [if_neg b] at cnt
  rw [if_neg (show A.loc q.b ∉ A.tape.ask i from b)]
  exact cnt.trans_lt (Nat.lt_succ_self 1)

theorem origin_group : A.loc q.b ∈ A.tape.groups t z :=
  Tape.mem_groups.mpr ⟨_,s.exact_old w.2.1 q.i.isLt a.root.pair a.hits.1 a.hits.2⟩

#print axioms deficit_group
#print axioms other_deficit
end Separate

end
end Aloha.Frame
