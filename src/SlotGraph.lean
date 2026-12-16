import FirstCount

/-! Witnesses from the labelled history. Retain the last occurrence
of an open triple containing at least two participating sources. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} (A : Frame P K t)

abbrev src (q : A.Player) := q.val.a
abbrev mate (q : A.Player) := q.val.b
abbrev org (q : A.Player) := q.val.i
def rev (q : A.Player) := decide (Fresh A.H (A.org q) (A.mate q))
def geo (q : A.Player) := q.property.1.geom
def members (j : Fin t) := univ.filter (fun q : A.Player => A.H j (A.src q))

def usable (j : Fin t) :=
  WasTriple A.H j ∧
  (∀ i, i < t → ¬ Internal A.H j i) ∧
  (∀ i : Fin t, (∀ a, A.H i a ↔ A.H j a) → i ≤ j) ∧
  2 ≤ (A.members j).card

abbrev Witness := {j // A.usable j}
def edges (i : A.Witness) := A.members i.val

variable {A} {i j : Fin t} {q r s : A.Player} {h : A.Witness} {x y : P}

theorem source_inj (v : A.Valid) : Function.Injective A.src :=
  fun p q g => Subtype.ext (p.property.1.unique q.property.1 v g)

theorem member_iff : q ∈ A.members i ↔ A.H i (A.src q) := by simp [members]
theorem edge_iff : q ∈ A.edges h ↔ A.H h.val (A.src q) := member_iff

theorem member_bound (v : A.Valid) (g : WasTriple A.H j) : (A.members j).card ≤ 3 := by
  obtain ⟨_,_,_,p⟩ := g
  rw [← p.arity,arity]
  exact card_le_card_of_injOn A.src (fun _ m => person.mpr (member_iff.mp m))
    (source_inj v).injOn

theorem sizes (v : A.Valid) : Sizes A.edges := by
  intro i
  have g := member_bound v i.property.1
  have h := i.property.2.2.2
  unfold edges
  omega

theorem cap_origin (v : A.Valid) (p : A.Player) :
    ((cluster A.org p).card:ℝ) ≤ Pricing.j (A.rev p) := by
  have l := p.property.1.live v
  have alt (q : A.Player) (m : q ∈ cluster A.org p) :
      A.src q = A.src p ∨ A.src q = A.mate p ∧ Fresh A.H (A.org p) (A.mate p) := by
    have e : A.org p = A.org q := by simpa [cluster] using m
    have h : First A.H (A.org q) (A.src q) (A.mate q) := (q.property.1.live v).start
    rw [← e] at h
    rcases (l.start.1.mem _).mp h.1.left with g|g
    · exact .inl g
    change A.src q = A.mate p at g
    exact .inr ⟨g,by rw [← g]; exact h.2⟩
  by_cases z : Fresh A.H (A.org p) (A.mate p)
  · have u : (cluster A.org p).card ≤ (people A.H (A.org p)).card := by
      apply card_le_card_of_injOn A.src _ (source_inj v).injOn
      intro q m
      exact person.mpr ((l.start.1.mem _).mpr ((alt q m).imp_right And.left))
    have r : (cluster A.org p).card ≤ 2 := u.trans_eq l.start.1.arity
    norm_num [Pricing.j,Numeric.kind,rev,z]
    exact_mod_cast r
  have s : cluster A.org p ⊆ {p} := fun q m => mem_singleton.mpr
    (source_inj v ((alt q m).resolve_right (fun g => z g.2)))
  have g := (card_le_card s).trans_eq (card_singleton p)
  norm_num [Pricing.j,Numeric.kind,rev,z]
  exact_mod_cast g

theorem diff_origins (v : A.Valid) (p : q ∈ A.edges h) (g : r ∈ A.edges h) (e : q ≠ r) :
    A.org q ≠ A.org r := by
  intro u
  have l := q.property.1.live v
  have f : Time.Pair A.H (A.org r) (A.src r) (A.mate r) := (r.property.1.live v).start.1
  rw [← u] at f
  have a : A.src r = A.mate q :=
    ((l.start.1.mem _).mp f.left).resolve_left (fun k => e (source_inj v k.symm))
  have b : A.H h.val (A.mate q) := by rw [← a]; exact edge_iff.mp g
  exact h.property.2.1 _ l.lt ⟨_,_,edge_iff.mp p,b,l.start.1⟩

theorem latest_witness (tr : Time.Triple A.H i (A.src q) (A.src r) y)
    (intact : ∀ j, j < t → ¬Internal A.H i j) :
    ∃ h : A.Witness, q ∈ A.edges h ∧ r ∈ A.edges h ∧ A.H h.val y := by
  let S := univ.filter (fun j : Fin t => ∀ x, A.H j x ↔ A.H i x)
  have w : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,fun _ => Iff.rfl⟩⟩
  let j := S.max' w
  have eq : ∀ x, A.H j x ↔ A.H i x := (mem_filter.mp (S.max'_mem w)).2
  have a : q ∈ A.members j := member_iff.mpr ((eq _).mpr tr.left)
  have b : r ∈ A.members j := member_iff.mpr ((eq _).mpr tr.mid)
  have tr' : Time.Triple A.H j (A.src q) (A.src r) y :=
    ⟨tr.ab,tr.ac,tr.bc,fun x => (eq x).trans (tr.mem x)⟩
  have us : A.usable j := by
    refine ⟨⟨_,_,_,tr'⟩,?_,?_,one_lt_card.mpr ⟨q,a,r,b,fun e => tr.ab (congrArg A.src e)⟩⟩
    · rintro k l ⟨x,z,m,n,p⟩
      exact intact k l ⟨_,_,(eq _).mp m,(eq _).mp n,p⟩
    intro k e
    exact le_max' S k (mem_filter.mpr ⟨mem_univ _,fun x => (e x).trans (eq x)⟩)
  exact ⟨⟨j,us⟩,a,b,(eq _).mpr tr.right⟩

theorem witness_old
    (tr : Time.Triple A.H h.val y (A.src q) (A.src r)) :
    OldWitness A.H t h.val (A.src q) (A.src r) y := by
  refine ⟨h.val.isLt,tr.cycle,?_,fun _ l => h.property.2.1 _ l⟩
  intro j u l p
  have a := h.property.2.2.1 ⟨j,l⟩ (fun x => (p.mem x).trans (tr.cycle.mem x).symm)
  exact (not_le_of_gt u) a

#print axioms sizes
#print axioms cap_origin
end
end Aloha.Frame
