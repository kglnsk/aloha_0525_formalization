import ReserveRegion

/-! Every restoring position pays only once per remaining role. Both
ordinary and increased offers use the same common outside support. -/
namespace Aloha.Tape
open Geometry
noncomputable section

def lengths {K : Type} (D : Tape K) (w : K → ℝ) (i : ℕ) := len w (D.ask i)

end
end Aloha.Tape
namespace Aloha.Frame
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K : Type} [Fintype K] {t : ℕ} {A : Frame Q K t} {x y d : Q}

variable {loc : P → K} {v : P} {k : ℕ} {R : Erasure (A.tape.history loc) A.H v}

theorem offer_role [Fintype P]
    (o : Offer (A.tape.history loc) k t (R.up x) (R.up y) v (R.up d)) :
    offerValue (A.tape.history loc) (A.tape.lengths A.w) k t (R.up x) (R.up y) v (R.up d)
      ≤ A.onRole (loc v) x := by
  obtain ⟨_,p,_,b⟩ := R.trace o
  have m : loc v ∈ A.region x := A.mem_region.mpr fun _ l _ q => R.must_hit o.first.2 l q
  have sub : A.region x ⊆ A.tape.ask k := fun _ h => A.mem_region.mp h _ o.lt _ p
  have e : len A.w (A.region x) ≤ A.tape.lengths A.w k := len_le A.wn sub
  rw [onRole,if_pos ⟨b,mem_sdiff.mpr ⟨m,o.outV⟩⟩,roleRate,offerValue]
  refine add_le_add (mul_le_mul_of_nonneg_left (f_anti e) mupos.le) ?_
  split
  · next h =>
      exact mul_le_mul (Erasure.bonus_le o h) (f2_anti e) (f2_range _).1 (A.add_range _).1
  exact mul_nonneg (A.add_range _).1 (f2_range _).1

theorem offer_sum [Fintype P] [Fintype Q] {a b c : P} (R : Erasure (A.tape.history loc) A.H v)
    (o : Offer (A.tape.history loc) k t a b v c) :
    offerValue (A.tape.history loc) (A.tape.lengths A.w) k t a b v c ≤
      ∑ x, A.onRole (loc v) x := by
  obtain ⟨x,rfl⟩ := R.lift a o.tr.bc
  obtain ⟨y,rfl⟩ := R.lift b (fun e => o.outV (e ▸ o.first.1.right))
  obtain ⟨d,rfl⟩ := R.lift c o.tr.ac
  exact (offer_role (R:=R) o).trans (single_le_sum (fun b _ => A.role_nn (loc v) b) (mem_univ x))

theorem final_rate (o : DClose (A.tape.history loc) k t (R.up x) (R.up y) v)
    (f : Fresh (A.tape.history loc) t v) :
    max (rho - initial (A.tape.lengths A.w k)) 0 ≤ A.onLast (loc v) := by
  obtain ⟨p,h⟩ := R.last_trace o f
  have m : loc v ∈ A.bothRegion := by
    apply A.mem_both.mpr
    intro i l a b r w
    rcases (R.keep_pair o.pair).same r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact R.must_hit o.free l w.flip
    exact R.must_hit o.free l w
  have n : loc v ∉ A.B := fun g => by
    have := (o.pair.mem v).mp g
    have := R.kept x
    have := R.kept y
    grind
  have e : len A.w A.bothRegion ≤ A.tape.lengths A.w k :=
    len_le A.wn fun _ z => A.mem_both.mp z k o.cl.lt _ _ (R.keep_pair o.pair) h
  rw [onLast,if_pos ⟨p,mem_sdiff.mpr ⟨m,n⟩⟩]
  exact (last_rate _).trans (mul_le_mul_of_nonneg_left (f_anti e) (by norm_num [delta,beta]))

theorem final_sum {a b : P} (R : Erasure (A.tape.history loc) A.H v)
    (o : DClose (A.tape.history loc) k t a b v) (f : Fresh (A.tape.history loc) t v) :
    max (rho - initial (A.tape.lengths A.w k)) 0 ≤ A.onLast (loc v) := by
  obtain ⟨x,rfl⟩ := R.lift a o.tr.ab.symm
  obtain ⟨y,rfl⟩ := R.lift b o.tr.ac.symm
  exact final_rate (R:=R) o f

#print axioms offer_sum
#print axioms final_sum
end
end Aloha.Frame
