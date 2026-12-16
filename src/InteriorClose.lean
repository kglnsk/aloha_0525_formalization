import InteriorFresh

/-! A group fully met by both current participants supplies a closing
triple. Neither participant may have paired with its exterior label,
since the other would then have missed a requirement in that group. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

namespace Parts
variable (s : A.Parts z x)
include s

variable (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)

omit [Fintype K] in
theorem old_triple (h : Time.Pair A.H t u v) (q : A.tape.shortOf t z i k)
    (a : A.H i u) (b : A.H i v) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Time.Triple A.H i d u v := by
  obtain ⟨d,f,n,_⟩ := s.unique_out q
  have y : A.loc d ∈ A.tape.ask i := f.symm ▸ (mem_sdiff.mp q.1.2.2.1).1
  refine ⟨d,f,n,triple_of_three ?_ y a b (fun e => n (e.symm ▸ h.left))
    (fun e => n (e.symm ▸ h.right)) h.ne⟩
  have a' : A.loc u ∈ A.tape.ask i := a
  have b' : A.loc v ∈ A.tape.ask i := b
  rw [s.total,s.pair h,q.2]
  change 1 + Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ 0) = _
  rw [count_one,count_one,count_zero,if_pos a',if_pos b']

include m h
theorem full_group (c : A.tape.covered t z) (q : A.tape.shortOf t z i k)
    (a : A.loc u ∈ A.tape.insideSet t z k) (b : A.loc v ∈ A.tape.insideSet t z k) :
    Closes A.H i t ∧ ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Time.Triple A.H i d u v := by
  obtain ⟨d,f,n,r⟩ := s.old_triple h q ((Tape.mem_inside.mp a).2 i q) ((Tape.mem_inside.mp b).2 i q)
  have w : ¬Earlier A.H t u d := fun e => (Tape.mem_missed.mp (s.old_missed m c h e)).2
    (by rw [f]; exact b)
  have g : ¬Earlier A.H t v d := fun e => (Tape.mem_missed.mp (s.old_missed m c h.flip e)).2
    (by rw [f]; exact a)
  refine ⟨⟨⟨_,_,_,r⟩,q.1.1.1,⟨_,_,r.mid,r.right,h⟩,?_⟩,d,f,n,r⟩
  have l := s.no_pair m c h.left h.right
  rintro j jt ⟨x,y,xm,ym,two⟩
  have ex := (r.mem x).mp xm
  have ey := (r.mem y).mp ym
  have nr := two.ne
  rcases ex with rfl|rfl|rfl <;> rcases ey with rfl|rfl|rfl
  all_goals first | exact nr rfl | exact w ⟨j,jt,two⟩ | exact w ⟨j,jt,two.flip⟩ |
    exact g ⟨j,jt,two⟩ | exact g ⟨j,jt,two.flip⟩ | exact l ⟨j,jt,two⟩ | exact l ⟨j,jt,two.flip⟩

theorem unused_group (c : A.tape.covered t z) (r : k ∈ A.tape.groups t z)
    (a : k ∉ A.tape.missed t z (A.loc u)) (b : k ∉ A.tape.missed t z (A.loc v)) :
    ∃ i, A.tape.shortOf t z i k ∧ Closes A.H i t ∧
      ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Time.Triple A.H i d u v := by
  obtain ⟨i,q⟩ := Tape.mem_groups.mp r
  exact ⟨i,q,s.full_group m h c q (by_contra fun n => a (Tape.mem_missed.mpr ⟨r,n⟩))
    (by_contra fun n => b (Tape.mem_missed.mpr ⟨r,n⟩))⟩

theorem both_fresh (c : A.tape.covered t z) (a : Fresh A.H t u) (b : Fresh A.H t v) :
    (A.tape.groups t z).card ≤ (closings A.H t).card := by
  have g (k : K) (m1 : k ∈ A.tape.groups t z) :
      ∃ i ∈ closings A.H t, A.tape.shortOf t z i k := by
    obtain ⟨i,p,f,_⟩ := s.unused_group m h c m1 (fun e => by
      obtain ⟨_,_,_,r⟩ := s.missed_old m h.flip e
      exact b.earlier r) (fun e => by
      obtain ⟨_,_,_,r⟩ := s.missed_old m h e
      exact a.earlier r)
    exact ⟨i,mem_closings.mpr f,p⟩
  choose i r p using g
  apply card_le_card_of_injective (f:=fun a => ⟨i a.val a.property,r a.val a.property⟩)
  rintro ⟨l,u⟩ ⟨k,v⟩ g
  apply Subtype.ext
  have e : i l u = i k v := congrArg Subtype.val g
  have f := p l u
  rw [e] at f
  exact f.1.unique (p k v).1

#print axioms unused_group
#print axioms both_fresh
end Parts

end
end Aloha.Frame
