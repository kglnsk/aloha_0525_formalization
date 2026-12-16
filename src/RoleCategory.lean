import RoleDeficit

/-! A reversible hit has the admissible price when only its own
group is present. With two pending groups it has the special price. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Separate
variable (a : A.Separate q) (w : A.Valid) (s : A.Parts z x)
include a w

omit a in
theorem cost_le (h : Time.Pair A.H t q.a v) : A.secondAmount q ≤ delta := by
  have b := w.2.2.2.verified.basic
  have f : 0 ≤ (A.data q).w :=
    add_nonneg ((A.data q).hu.trans (A.data q).uw) (A.data q).he
  have e := mul_nonneg b.sigma_nn f
  rw [secondAmount,h.arity]
  cases g : A.kind q
  · exact b.d1_le
  · exact (sub_le_self _ b.bonus_nn).trans (sub_le_self _ e)
  exact sub_le_self _ e

include s
theorem one_group (e : (A.tape.groups t z).card ≤ 1) : A.kind q = Exterior.admissible := by
  apply (Tape.category_regular w.1).mpr
  intro i g
  obtain ⟨k,h,n⟩ := a.deficit_group s g
  exact n (card_le_one.mp e _ (Tape.mem_groups.mpr ⟨i,h⟩) _ (a.origin_group w s))

theorem with_other {k : K} (r : A.tape.ready t z) (m : k ∈ A.tape.groups t z)
    (n : k ≠ A.loc q.b) : A.kind q = Exterior.special := by
  have y := a.origin_group w s
  have g : A.tape.groups t z = {k,A.loc q.b} := (eq_of_subset_of_card_le
    (show ({k,A.loc q.b} : Finset K) ⊆ A.tape.groups t z by simp [m,y,insert_subset_iff])
    (by simp [r.2.2.1,n])).symm
  obtain ⟨i,h⟩ := Tape.mem_groups.mp m
  have p := h.1.2.1
  have l := (mem_sdiff.mp h.1.2.2.1).2
  have e : k ∈ A.rest q := by
    obtain ⟨d,f,j⟩ := s.outside_iff.mp p
    exact A.rest_mem.mpr ⟨d,fun u => f (u.symm ▸ a.hits.1),
      fun u => n (j.symm.trans (congrArg A.loc u)),j⟩
  apply (Tape.category_special w.1).mpr
  refine ⟨⟨i,a.other_deficit w s h n⟩,k,⟨e,r.2.2.2 k m,l⟩,?_⟩
  intro j u
  obtain ⟨d,f,hb⟩ := a.deficit_group s u
  have b : d ∈ A.tape.groups t z := Tape.mem_groups.mpr ⟨j,f⟩
  rw [g,mem_insert,mem_singleton] at b
  exact b.resolve_right hb ▸ (mem_sdiff.mp f.1.2.2.1).1

theorem two_groups (r : A.tape.ready t z) : A.kind q = Exterior.special := by
  by_contra ng
  have g : A.tape.groups t z ⊆ {A.loc q.b} :=
    fun k m => mem_singleton.mpr (by_contra fun n => ng (a.with_other w s r m n))
  have p := card_le_card g
  rw [r.2.2.1,card_singleton] at p
  omega

theorem two_price (r : A.tape.ready t z) (h : Time.Pair A.H t q.a v)
    (c : A.tape.covered t z) : A.secondAmount q ≤
      delta - A.n.sigma * len A.w (A.tape.insideSet t z (A.loc q.b)) - A.n.bonus :=
  a.special w h (a.two_groups w s r)
    (s.shared_inside w.2.1 c a.hits.1 (a.root.one w.2.1) a.root.earlier)

#print axioms two_price
end Separate

end
end Aloha.Frame
