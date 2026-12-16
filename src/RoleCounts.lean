import Role

/-! Translate erasure of packet occurrences into counts of distinct
labels. The deletion tests in the graph use the same labels. -/
namespace Aloha
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

namespace Frame
variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} (A : Frame P K t)
  {q : Role P t} {j : ℕ} {y d : P}

def residual (q : Role P t) (S : Finset K) :=
  ((univ.erase q.a).erase q.b).filter fun d => A.loc d ∈ S

def deficit (q : Role P t) (j : ℕ) := A.tape.short t (A.loc q.b) (A.rest q) j

omit [Fintype K] in
theorem residual_card (q : Role P t) (S : Finset K) :
    Poisson.count S (A.rest q) = (A.residual q S).card := cloud_count _ _ _

omit [Fintype K] in
theorem mem_residual {S : Finset K} :
    d ∈ A.residual q S ↔ A.loc d ∈ S ∧ d ≠ q.a ∧ d ≠ q.b := by
  simp [residual]
  tauto

omit [Fintype K] in
theorem residual_pos {S : Finset K} :
    0 < Poisson.count S (A.rest q) ↔ ∃ d, A.loc d ∈ S ∧ d ≠ q.a ∧ d ≠ q.b := by
  rw [A.residual_card,card_pos]
  exact ⟨fun ⟨a,h⟩ => ⟨a,A.mem_residual.mp h⟩,fun ⟨a,h⟩ => ⟨a,A.mem_residual.mpr h⟩⟩

omit [Fintype K] in
theorem residual_one {S : Finset K} :
    Poisson.count S (A.rest q) = 1 ↔
      ∃ d, ∀ v, (A.loc v ∈ S ∧ v ≠ q.a ∧ v ≠ q.b) ↔ v = d := by
  rw [A.residual_card,card_eq_one]
  simp only [Finset.ext_iff,mem_residual,mem_singleton]

omit [Fintype K] in
theorem residual_two {S : Finset K} :
    2 ≤ Poisson.count S (A.rest q) ↔
      Two (fun v => A.loc v ∈ S ∧ v ≠ q.a ∧ v ≠ q.b) := by
  rw [A.residual_card,show 2=1+1 from rfl,← Nat.lt_iff_add_one_le,one_lt_card]
  simp only [mem_residual,Two]
  constructor
  · rintro ⟨a,u,b,v,n⟩
    exact ⟨a,b,u,v,n⟩
  rintro ⟨a,b,u,v,n⟩
  exact ⟨a,u,b,v,n⟩

omit [Fintype K] in
theorem rest_mem {v : K} :
    v ∈ A.rest q ↔ ∃ d, d ≠ q.a ∧ d ≠ q.b ∧ A.loc d = v := by
  rw [rest,others,cloud_mem]
  simp only [mem_erase,mem_univ,and_true]
  exact ⟨fun ⟨d,⟨b,a⟩,e⟩ => ⟨d,a,b,e⟩,fun ⟨d,a,b,e⟩ => ⟨d,⟨b,a⟩,e⟩⟩

omit [Fintype K] in
theorem role_count (e : q.a ≠ q.b) (j : ℕ) :
    arity A.H j = Poisson.count (A.tape.ask j) (A.rest q) +
      (if A.H j q.b then 1 else 0) + (if A.H j q.a then 1 else 0) := by
  rw [← Tape.count_history,← others_eq A.loc e,count_one,count_one]
  simp [Tape.history,rest]

variable {A}

theorem positive.defect (p : A.positive q) (v : A.Valid) (j : Fin t) :
    Defect (Before A.H t) (A.H t) q.a q.b j ↔ A.deficit q j := by
  let Q := A.tape.ask j
  have g : (Two fun d => A.H j d ∧ ¬A.H t d ∧ d ≠ q.a) ↔
      2 ≤ Poisson.count (Q \ A.B) (A.loc q.b ::ₘ A.rest q) := by
    have e : A.loc q.b ::ₘ A.rest q = cloud (univ.erase q.a) A.loc :=
      cloud_cons _ (mem_erase.mpr ⟨p.ne.symm,mem_univ _⟩)
    rw [e,cloud_count,show 2=1+1 from rfl,← Nat.lt_iff_add_one_le,one_lt_card]
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_sdiff,Two,Tape.history,Q,B]
    grind
  unfold Defect
  change Two (fun d => A.loc d ∈ Q ∧ d ≠ q.a ∧ d ≠ q.b) ∧
    ¬Two (fun d => A.H j d ∧ ¬A.H t d ∧ d ≠ q.a) ↔ _
  rw [← A.residual_two,g,count_one]
  have r : A.loc q.b ∉ A.B := p.acts.out.2
  simp only [mem_sdiff,r,not_false_eq_true,and_true,not_le,deficit,Tape.short,Q,B]
  refine ⟨fun h => ⟨⟨j.isLt,?_⟩,h⟩,fun h => h.2⟩
  apply (v.2.1.busy_iff j.isLt).mpr
  rw [collision_arity,A.role_count p.ne]
  exact h.1.trans (by omega)

theorem positive.vertex (p : A.positive q) (v : A.Valid) :
    Aloha.Vertex (Before A.H t) (A.H t) q.a q.b := by
  have l := p.live v
  refine ⟨p.acts.out.1,p.acts.out.2,⟨p.ne,q.i,l.start.1.mem⟩,?_,?_⟩
  · rintro d ⟨n,j,h⟩
    exact (l.only j.isLt ⟨n,h⟩).symm
  intro j y u z
  have yj : A.H j y := ((z y).mpr rfl).1
  have b : A.tape.busy j := by
    by_contra x
    exact disjoint_left.mp (v.1 j.isLt (Nat.lt_succ_self _) x) yj u
  apply ((A.tape.band_T t q.i v.1).mp p.acts.2.1).2.2 j ⟨j.isLt,b⟩
  · exact A.residual_one.mpr ⟨y,z⟩
  apply Nat.eq_zero_of_le_zero
  rw [← Nat.not_lt,A.residual_pos]
  rintro ⟨d,h,g,f⟩
  have r := mem_sdiff.mp h
  have e := (z d).mp ⟨r.1,g,f⟩
  exact r.2 (e.symm ▸ u)

theorem positive.free_mate (p : A.positive q) (v : A.Valid) (r : A.H t y) :
    ¬ Earlier A.H t q.b y := by
  rintro ⟨i,u,h⟩
  exact notMateOfBackground (p.vertex v) r ⟨h.ne,⟨i,u⟩,h.mem⟩

#print axioms positive.vertex
#print axioms positive.defect
end Frame
end
end Aloha
