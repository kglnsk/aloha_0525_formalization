import CrossPrivate

/-! Exterior and current occurrences of a labelled cloud. Projection
to either multiset commutes with the assignment of atom names.
No injectivity hypothesis is needed. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype P] {t : ℕ} {A : Frame P K t}



structure Parts (A : Frame P K t) (z x : Multiset K) : Prop where
  out : Poisson.count A.B z = 0
  inn : Within A.B x
  all : A.z = z+x

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}
namespace Parts
variable (s : A.Parts z x)
include s

theorem ar : arity A.H t = x.card := by
  rw [← Tape.count_history]
  change Poisson.count A.B A.z = _
  rw [s.all,count_add,s.out,zero_add,count_self s.inn]

theorem total (i : ℕ) :
    arity A.H i = Poisson.count (A.tape.ask i) z + Poisson.count (A.tape.ask i) x := by
  rw [← Tape.count_history]
  change Poisson.count (A.tape.ask i) A.z = _
  rw [s.all,count_add]

theorem outer (i : ℕ) :
    Poisson.count (A.tape.ask i \ A.B) A.z = Poisson.count (A.tape.ask i) z := by
  rw [s.all,count_add,Tape.count_outside s.out,
    count_disjoint s.inn (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a),add_zero]

theorem project : Reference.Word.before A.B A.z = z ∧ Reference.Word.after A.B A.z = x := by
  unfold Reference.Word.before Reference.Word.after
  rw [s.all,Multiset.filter_add,Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ m => Tape.no_hit s.out m),
    Multiset.filter_eq_nil.mpr (fun k h => not_not.mpr (s.inn k h)),
    Multiset.filter_eq_nil.mpr (fun _ m => Tape.no_hit s.out m),
    Multiset.filter_eq_self.mpr s.inn,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

theorem cloud_in : cloud (people A.H t) A.loc = x := by
  rw [← s.project.2,Reference.Word.after,cloud_filter]
  congr 1; ext; simp [Tape.history,B]

theorem inside_iff : k ∈ x ↔ ∃ u, A.H t u ∧ A.loc u = k := by
  rw [← s.cloud_in,cloud_mem]
  simp only [person]

theorem outside_iff : k ∈ z ↔ ∃ u, ¬A.H t u ∧ A.loc u = k := by
  rw [← s.project.1,Reference.Word.before,cloud_filter,cloud_mem]
  simp [Tape.history,B]

theorem in_now (g : A.H t u) : A.loc u ∈ x := s.inside_iff.mpr ⟨u,g,rfl⟩
theorem not_now (g : ¬A.H t u) : A.loc u ∈ z := s.outside_iff.mpr ⟨u,g,rfl⟩

theorem single (h : Single A.H t u) : x = {A.loc u} := by
  rw [← s.cloud_in,single_set.mp h]
  simp [cloud]

theorem pair (h : Time.Pair A.H t u v) : x = A.loc u ::ₘ {A.loc v} := by
  rw [← s.cloud_in,(pair_set.mp h).2]
  simp [cloud,h.ne]

theorem triple (h : Time.Triple A.H t u v y) : x = A.loc u ::ₘ A.loc v ::ₘ {A.loc y} := by
  rw [← s.cloud_in,(triple_set.mp h).2.2.2]
  simp [cloud,h.ab,h.ac,h.bc]

theorem single_full (h : Single A.H t u) : A.z = A.loc u ::ₘ z := by
  rw [s.all,s.single h,add_comm,Multiset.singleton_add]

theorem pair_full (h : Time.Pair A.H t u v) : A.z = A.loc u ::ₘ A.loc v ::ₘ z := by
  rw [s.all,s.pair h,add_comm,Multiset.cons_add,Multiset.singleton_add]

theorem triple_full (h : Time.Triple A.H t u v y) :
    A.z = A.loc u ::ₘ A.loc v ::ₘ A.loc y ::ₘ z := by
  rw [s.all,s.triple h,add_comm,Multiset.cons_add,Multiset.cons_add,Multiset.singleton_add]

theorem rest_pair (h : Time.Pair A.H t u v) : others A.loc u v = z := by
  have g : A.loc u ::ₘ A.loc v ::ₘ others A.loc u v = A.z := others_eq _ h.ne
  rw [s.pair_full h] at g
  simpa only [Multiset.cons_inj_right] using g

#print axioms rest_pair
#print axioms triple
end Parts

end
end Aloha.Frame
