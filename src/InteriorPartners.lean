import InteriorOld

/-! With no empty exterior query, the previous partners of one
participant correspond exactly to the groups missed by the other.
Earlier exact pairs separate their exterior labels. -/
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


theorem missed_old (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
    (w : k ∈ A.tape.missed t z (A.loc v)) :
    ∃ d, A.loc d = k ∧ ¬A.H t d ∧ Earlier A.H t u d := by
  obtain ⟨i,r,n⟩ := (Tape.missed_iff h.right).mp w
  have g : 2 ≤ arity A.H i := collision_arity.mp ((m.busy_iff r.1.1.1).mp r.1.1.2)
  rw [s.total,r.2] at g
  have e : Poisson.count (A.tape.ask i) x = 1 ∧ A.loc u ∈ A.tape.ask i := by
    rw [s.pair h] at g ⊢
    have d : Poisson.count (A.tape.ask i) {A.loc v} = 0 := by
      change Poisson.count _ (A.loc v ::ₘ 0) = _
      rw [count_one,if_neg n,count_zero]
    rw [count_one,d] at g ⊢
    split at g <;> first | omega | simp_all only [if_true,zero_add,and_self]
  obtain ⟨d,f,a,p⟩ := s.private_pair r h.left e.2 e.1
  exact ⟨d,f,a,i,r.1.1.1,p⟩

theorem old_missed (m : A.tape.Matches t A.z) (c : A.tape.covered t z)
    (h : Time.Pair A.H t u v) (q : Earlier A.H t u d) :
    A.loc d ∈ A.tape.missed t z (A.loc v) := by
  have b : ¬A.H t d := fun a => s.no_pair m c h.left a q
  obtain ⟨i,a,r⟩ := q
  refine (Tape.missed_iff h.right).mpr ⟨i,s.exact_old m a r h.left b,?_⟩
  intro g
  exact b (((r.mem v).mp g).resolve_left h.ne.symm ▸ h.right)

omit s [Fintype K] [Fintype P] in
theorem label_unique (a : A.H t u) (b : ¬A.H t d) (p : Earlier A.H t u d)
    (g : A.loc d = A.loc e) : d = e := by
  obtain ⟨i,_,r⟩ := p
  have q : A.loc e ∈ A.tape.ask i := g ▸ (show A.loc d ∈ _ from r.right)
  have f : e ≠ u := by
    rintro rfl
    exact b (show A.loc d ∈ A.B from g.symm ▸ (show A.loc e ∈ A.B from a))
  exact (((r.mem e).mp q).resolve_left f).symm

theorem missing_multiple (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
    (w : A.tape.missingTwo t z (A.loc v)) :
    Multiple A.H t u ∧ ∀ d, Earlier A.H t u d → ¬Delivered A.H t d := by
  obtain ⟨a,b,l,e⟩ := card_eq_two.mp w.2.1
  obtain ⟨d,g,_,p⟩ := s.missed_old m h (show a ∈ _ by rw [e]; simp)
  obtain ⟨f,r,_,q⟩ := s.missed_old m h (show b ∈ _ by rw [e]; simp)
  exact ⟨⟨d,f,p,q,fun x => l (g.symm.trans ((congrArg A.loc x).trans r))⟩,
    fun _ n => m.pending_iff.mp (w.2.2 _ (s.old_missed m w.1 h n))⟩

theorem few_unique (m : A.tape.Matches t A.z) (c : A.tape.covered t z)
    (h : Time.Pair A.H t u v) (w : (A.tape.missed t z (A.loc v)).card ≤ 1) :
    ¬Multiple A.H t u := by
  rintro ⟨d,e,q,r,n⟩
  exact n (label_unique h.left (fun a => s.no_pair m c h.left a q) q
    (card_le_one.mp w _ (s.old_missed m c h q) _ (s.old_missed m c h r)))

theorem single_old (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
    (f : A.tape.crossSingle t A.w A.n (A.loc u) (A.loc v ::ₘ z) ≠ 0) :
    Multiple A.H t u ∧ ∀ d, Earlier A.H t u d → ¬Delivered A.H t d :=
  s.missing_multiple m h (Tape.single_missing h.right f)

#print axioms single_old
#print axioms few_unique
end Parts

end
end Aloha.Frame
