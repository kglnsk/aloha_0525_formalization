import OneLineChoice

/-! Separate the two possible one-point insertions. Each is charged
to the label that has at least two previous partners. The ordinary
two-point insertion is then impossible. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


abbrev insertion (A : Frame P K t) (z : Multiset K) (u v : P) :=
  A.tape.crossSingle t A.w A.n (A.loc u) (A.loc v ::ₘ z)

abbrev doubleFee (A : Frame P K t) (z : Multiset K) (u v : P) :=
  2*A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) z

theorem insertion_le (w : A.Valid) (z : Multiset K) (u v : P) :
    A.insertion z u v ≤ A.a*A.n.G1/2 := by
  rw [← length_at w]
  exact Tape.single_le A.wn w.2.2.2.verified.basic _ _ _ _

namespace Parts
variable (s : A.Parts z x) (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
include s h

theorem transfers : A.crossFee = A.doubleFee z u v + (A.insertion z u v + A.insertion z v u) := by
  rw [crossFee,s.pair_full h,Tape.pair_cross s.out]

include m
theorem no_insertion (n : ¬Multiple A.H t u) : A.insertion z u v = 0 :=
  by_contra fun a => n (s.single_old m h a).1

theorem no_double (n : Multiple A.H t u) : A.doubleFee z u v = 0 := by
  have g : A.tape.crossPair t A.w A.n (A.loc v) (A.loc u) z = 0 := by
    by_contra a
    exact s.few_unique m (Tape.pair_support a).1.1 h (Tape.empty_few s.out a) n
  rw [doubleFee,Tape.crossPair_swap,g,mul_zero]

theorem mixed_transfer (fr : Fresh A.H t v) (n : Multiple A.H t u) :
    A.crossFee = A.insertion z u v := by
  rw [s.transfers h,s.no_double m h n,s.no_insertion m h.flip (fun e => e.notFresh fr),
    add_zero,zero_add]

theorem old_light (fr : Fresh A.H t v) (e : ¬Multiple A.H t u)
    (b : ¬A.tape.ready t z) : A.crossFee = 0 := by
  rw [s.pair_short m h fr e,Tape.blank_pair b,mul_zero]

#print axioms mixed_transfer
#print axioms old_light
end Parts

end
end Aloha.Frame
