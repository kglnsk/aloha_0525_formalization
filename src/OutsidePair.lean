import SingleGroup

/-! A reserve on a mixed pair leaves a witness on the fixed exterior.
It is independent of the second position and of packet numbering.
At the singleton this witness precludes a reversible hit. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


def outsidePair (D : Tape K) (t : ℕ) (z : Multiset K) (k d : K) :=
  ∃ i, D.Seen t i ∧ d ∈ D.ask i ∧ k ∉ D.ask i ∧ Poisson.count (D.ask i) z = 2

end
end Aloha.Tape

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (m : A.tape.Matches t A.z)
include s

omit [Fintype K] in
theorem external (h : Time.Pair A.H t u v) (g : Time.Pair A.H i d e)
    (a : ¬A.H t d) (b : ¬A.H t e) : ¬A.H i u ∧ Poisson.count (A.tape.ask i) z = 2 := by
  have n (y : P) (c : A.H t y) : A.loc y ∉ A.tape.ask i := by
    intro l
    rcases (g.mem y).mp l with rfl|rfl
    · exact a c
    exact b c
  have f := (s.total i).symm.trans g.arity
  rw [s.pair h] at f
  change Poisson.count _ z + Poisson.count _ (A.loc u ::ₘ A.loc v ::ₘ 0) = 2 at f
  rw [count_one,count_one,count_zero,if_neg (n u h.left),if_neg (n v h.right)] at f
  exact ⟨n u h.left,f⟩

omit [Fintype K] in
theorem no_outer (h : Single A.H t u) (f : ∀ i, i < t → ∀ e, Time.Pair A.H i d e → u = e) :
    ¬A.tape.outsidePair t z (A.loc u) (A.loc d) := by
  rintro ⟨i,l,a,b,c⟩
  have g : arity A.H i = 2 := by
    rw [s.total,s.single h,c]
    change 2 + Poisson.count _ (A.loc u ::ₘ 0) = _
    rw [count_one,if_neg b,count_zero]
  obtain ⟨e,q⟩ := (pair_here (show A.H i d from a)).mp g
  exact b (show A.H i u from (f i l.1 _ q).symm ▸ q.right)

include m
theorem reserve_trace (c : A.tape.covered t z) (h : Time.Pair A.H t u v)
    (b : Backed A.H t u) {k : K} (g : A.tape.groups t z = {k}) :
    A.tape.outsidePair t z (A.loc u) k := by
  obtain ⟨d,e,y,⟨j,l,p⟩,q,r⟩ := b
  have a := (Tape.mem_missed.mp (s.old_missed m c h y)).1
  rw [g,mem_singleton] at a
  obtain ⟨n,f⟩ := s.external h p q r
  exact ⟨j,m.seen_of_pair l p,a ▸ (show A.loc d ∈ A.tape.ask j from p.left),n,f⟩

end Parts
namespace Separate
variable (a : A.Separate q) (w : A.Valid) (s : A.Parts z x)
include a w s

theorem clear_single (h : Single A.H t q.a) :
    ¬A.tape.outsidePair t z (A.loc q.a) (A.loc q.b) :=
  s.no_outer h (fun _ l _ p => (a.reverse w).only l p)

end Separate

end
end Aloha.Frame
