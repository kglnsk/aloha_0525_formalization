import InteriorParts

/-! A private requirement is an earlier exact pair of labels.
An exterior occurrence in a deficient query has a unique label even
when several other atoms carry repeated packets. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype P] {t : ℕ} {A : Frame P K t}


variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

namespace Parts
variable (s : A.Parts z x)
include s


theorem unique_out (r : A.tape.shortOf t z i k) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ ∀ y, A.H i y → ¬A.H t y → y = d := by
  obtain ⟨d,a,f⟩ := s.outside_iff.mp r.1.2.1
  refine ⟨d,f,a,?_⟩
  have b := (s.outer i).trans r.2
  rw [Frame.z,cloud_count] at b
  obtain ⟨y,e⟩ := card_eq_one.mp b
  have q (v : P) (h : A.loc v ∈ A.tape.ask i \ A.B) : v = y :=
    mem_singleton.mp (e ▸ (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact fun v m n => (q v (mem_sdiff.mpr ⟨m,n⟩)).trans
    (q d (f.symm ▸ r.1.2.2.1)).symm

theorem private_pair (r : A.tape.shortOf t z i k) (p : A.H t u) (g : A.H i u)
    (e : Poisson.count (A.tape.ask i) x = 1) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Time.Pair A.H i u d := by
  obtain ⟨d,f,b,_⟩ := s.unique_out r
  have w : A.loc d ∈ A.tape.ask i := f.symm ▸ (mem_sdiff.mp r.1.2.2.1).1
  refine ⟨d,f,b,pair_of_two ?_ g w (fun q => b (q ▸ p))⟩
  rw [s.total,r.2,e]

theorem private_earlier (p : Time.Triple A.H t u v y)
    (r : A.tape.privateTo t z (A.loc u) (A.loc v) (A.loc y) k) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Earlier A.H t u d := by
  obtain ⟨i,a,b,c,g⟩ := r
  have l : Poisson.count (A.tape.ask i) x = 1 := by
    rw [s.triple p]
    change Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ A.loc y ::ₘ 0) = _
    rw [count_one,count_one,count_one,if_pos b,if_neg c,if_neg g,count_zero]
  obtain ⟨d,f,h,q⟩ := s.private_pair a p.left b l
  exact ⟨d,f,h,i,a.1.1.1,q⟩

theorem exact_old (m : A.tape.Matches t A.z) (h : i < t)
    (p : Time.Pair A.H i u v) (a : A.H t u) (b : ¬A.H t v) :
    A.tape.shortOf t z i (A.loc v) := by
  have c : Poisson.count (A.tape.ask i \ A.B) A.z = 1 := by
    rw [Frame.z,cloud_count,card_eq_one]
    refine ⟨v,?_⟩
    ext d
    change d ∈ univ.filter (fun y => A.loc y ∈ A.tape.ask i \ A.B) ↔ _
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_singleton]
    change A.H i d ∧ ¬A.H t d ↔ d = v
    rw [p.mem]
    grind
  have w := (s.outer i).symm.trans c
  exact ⟨⟨m.seen_of_pair h p,s.not_now b,mem_sdiff.mpr ⟨p.right,b⟩,
    (Tape.count_outside s.out i).trans w⟩,w⟩

theorem exact_inner (p : Time.Pair A.H i u v) (a : A.H t u) (b : A.H t v) :
    Poisson.count (A.tape.ask i) z = 0 := by
  rw [← s.outer,Frame.z,cloud_count,card_eq_zero,eq_empty_iff_forall_notMem]
  intro d h
  obtain ⟨q,r⟩ := mem_sdiff.mp (mem_filter.mp h).2
  rcases (p.mem d).mp q with rfl|rfl
  · exact r a
  exact r b

theorem no_pair (m : A.tape.Matches t A.z) (c : A.tape.covered t z)
    (a : A.H t u) (b : A.H t v) : ¬Earlier A.H t u v := by
  rintro ⟨i,g,q⟩
  have n := c i (m.seen_of_pair g q)
  rw [Tape.count_outside s.out,s.exact_inner q a b] at n
  exact Nat.lt_irrefl _ n

#print axioms private_earlier
#print axioms exact_old
end Parts

end
end Aloha.Frame
