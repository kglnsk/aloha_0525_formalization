import WingCoverage

/-! All two-point configurations avoiding E have nonpositive excess,
except possibly those meeting both wings of two pending groups. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z)
  (p : A.tape.Catalog t W) (o : ¬meets (W.window z).E x)
include s w

include c in
theorem joined_cover (h : Time.Pair A.H t q.a r.a) (f : A.Separate q) (g : A.Separate r)
    {k : K} (m : k ∈ A.tape.groups t z) : meets (A.tape.insideSet t z k) x := by
  by_contra v
  have t1 : k ∈ A.tape.missed t z (A.loc r.a) :=
    Tape.mem_missed.mpr ⟨m,fun b => v ⟨_,s.in_now h.right,b⟩⟩
  have t2 : k ∈ A.tape.missed t z (A.loc q.a) :=
    Tape.mem_missed.mpr ⟨m,fun b => v ⟨_,s.in_now h.left,b⟩⟩
  rw [s.split_miss w c f h,mem_singleton] at t1
  rw [s.split_miss w c g h.flip,mem_singleton] at t2
  exact mates_ne w f g h (t1.symm.trans t2)

include p o

theorem away_old (h : Time.Pair A.H t u v) : ¬Fresh A.H t u :=
  fun a => o ⟨_,s.in_now h.right,(s.pair_fresh w.2.1 p h).mp a⟩

theorem not_ready_pair (c : A.tape.covered t z) (n : ¬A.tape.ready t z)
    (b : x.card = 2) : A.slotCost W ≤ A.limit := by
  obtain ⟨u,v,h⟩ := of_two (s.ar.trans b)
  refine s.ordinary_pair w c h (s.away_old w p o h) (s.away_old w p o h.flip)
    (by rw [doubleFee,Tape.blank_pair n,mul_zero]) ?_
  rintro ⟨q,f,rfl⟩ ⟨r,g,rfl⟩
  exact (s.joined_close w c f g h n).ge

theorem off_wing_pair {k l : K} (f : A.tape.ready t z) (g : A.tape.groups t z = {k,l})
    (n : ¬both (A.tape.wing t z k l) (A.tape.wing t z l k) x)
    (b : x.card = 2) : A.slotCost W ≤ A.limit := by
  obtain ⟨u,v,h⟩ := of_two (s.ar.trans b)
  have f0 : A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) z = 0 :=
    by_contra fun a => n (p.charge_both g s.out f o (s.in_now h.left) (s.in_now h.right) a)
  refine s.ordinary_pair w f.1 h (s.away_old w p o h) (s.away_old w p o h.flip)
    (by rw [doubleFee,f0,mul_zero]) ?_
  rintro ⟨q,j,rfl⟩ ⟨r,d,rfl⟩
  obtain ⟨_,i,m⟩ := s.joined_cover w f.1 h j d (show k ∈ _ by rw [g]; simp)
  obtain ⟨_,a,e⟩ := s.joined_cover w f.1 h j d (show l ∈ _ by rw [g]; simp)
  exact False.elim (n (p.on_both g s.out f o i a m e))

#print axioms not_ready_pair
#print axioms off_wing_pair
end Parts

end
end Aloha.Frame
