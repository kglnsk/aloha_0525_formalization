import ClosedCost
/-!
All eight rows of the charge table, pointwise for an arbitrary
finite collection with one sampled preimage per changed split and label.
The units are J/300 for φ = 77/100.
-/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {k t u : Nat}
  {S : Finset (Ticket P)} {q w : Ticket P} {a b d x y : P}

theorem openCost (r : Rows C k S) (op : ¬Closed C.now k) (tr : WasTriple C.now k) :
    bill C S ≤ 2724 :=
  splitBill (n := 1800) (m := 924) r
    (fun _ _ h o => ordinaryAll h o op tr) (fun _ _ h e => extraAll h e)

theorem oneFreshCost (r : Rows C k S) (cl : Closes C.now k t) (p : Pair C.now t a b)
    (fb : Fresh C.now t b) : bill C S ≤ 2124 := by
  apply splitBill (n := 1200) (m := 924) r
  · intro T _ h o
    exact ordinaryExcept h o cl.opened (cl.both p).2
      (fun z hz e => h.sourcePaired hz cl (e.symm ▸ fb))
  · exact fun _ _ h e => extraAll h e

theorem noMarkTarget (r : Rows C k S) (hq : q ∈ S) (e : Extra C q)
    (p : Pair C.now t a b) (na : ¬Fresh C.now t a) (fb : Fresh C.now t b)
    (nd : ¬DD C.now t) : q.x ≠ b := by
  intro eq
  obtain ⟨_,m,f,_⟩ := (r.good hq).atMark e.1
  rw [eq] at f
  obtain ⟨l,_⟩ := f.unique ⟨p.flip,fb⟩
  subst t
  rcases m.2 with ⟨⟨x,y,h,fx,fy⟩,_⟩|⟨h,_⟩
  · have := p.same h
    grind
  · exact nd h

theorem noDCost (r : Rows C k S) (cl : Closes C.now k t) (p : Pair C.now t a b)
    (na : ¬Fresh C.now t a) (fb : Fresh C.now t b) (nd : ¬DD C.now t) :
    bill C S ≤ 1662 := by
  have hb := (cl.both p).2
  have ns : ∀ q ∈ S, through C q ≠ b := fun _ hq e => r.sourcePaired hq cl (e.symm ▸ fb)
  apply splitBill (n := 1200) (m := 462) r
  · exact fun _ sub h o => ordinaryExcept h o cl.opened hb (fun z hz => ns z (sub hz))
  · intro T sub h e
    exact extraExcept h e hb
      (fun z hz => ⟨ns z (sub hz),noMarkTarget h hz (e z hz) p na fb nd⟩)

theorem markedU (r : Rows C k S) (m : Mark C.now k t) (h : UU C.now t) :
    bill C S = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply nothing
  intro q hq
  have e := r.atSlot hq
  exact ((r.good hq).bothFree (e.symm ▸ m.1) h).2.1 (e.symm ▸ m)

theorem supplementary (r : Rows C k S) (c : Closes C.now k t) (h : UU C.now t) :
    bill C S ≤ 600 := by
  have o : Ordinary C S := by
    intro q hq e
    exact ((r.good hq).bothFree ((r.atSlot hq).symm ▸ c) h).1 e.1
  obtain ⟨a,b,p,fa,fb⟩ := h
  have miss : ∀ z ∈ S, through C z ≠ a ∧ through C z ≠ b :=
    fun z hz => ⟨fun e => r.sourcePaired hz c (e.symm ▸ fa),
                  fun e => r.sourcePaired hz c (e.symm ▸ fb)⟩
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨ha,hb⟩ := c.both p
    exact oneSource r o c.opened (a := through C z) (fun w hw =>
      (r.tr hz).only ha hb p.ne (miss z hz).1 (miss z hz).2
        (r.source hw) (miss w hw).1 (miss w hw).2)
  · exact nothing (fun q hq => ne ⟨q,hq⟩)

theorem dDirection (r : Rows C k S) (hq : q ∈ S) (m : Mark C.now k t)
    (tr : Triple C.now k d a b) (p : Pair C.now t a b) (fb : Fresh C.now t b) :
    through C q = d ∧ q.x = a ∧ ¬Fresh C.now t d := by
  have g := r.good hq
  obtain ⟨u,_,n,_⟩ := g.markD ((r.atSlot hq).symm ▸ m)
  have := u.same p
  have e : q.x = a := by grind
  have y : third C q = b := by grind
  have h := r.tr hq
  rw [e,y] at h
  have src := h.first tr
  exact ⟨src,e,src ▸ r.sourcePaired hq m.1⟩

theorem markedD (r : Rows C k S) (m : Mark C.now k t)
    (tr : Triple C.now k d a b) (p : Pair C.now t a b) (fb : Fresh C.now t b) :
    bill C S ≤ 762 := by
  apply splitBill (n := 300) (m := 462) r
  · intro T _ h o
    exact oneOrdinary h o m.1.opened (fun _ hz => (dDirection h hz m tr p fb).1)
      (fun _ hz => (dDirection h hz m tr p fb).2.1)
  · intro T _ h e
    exact singleTarget h e (fun _ hz => (dDirection h hz m tr p fb).2.1)

theorem markedDFree (r : Rows C k S) (m : Mark C.now k t)
    (tr : Triple C.now k d a b) (p : Pair C.now t a b) (fb : Fresh C.now t b)
    (fd : Fresh C.now t d) : bill C S = 0 :=
  Nat.eq_zero_of_le_zero (nothing (fun _ hq => (dDirection r hq m tr p fb).2.2 fd))

/-- The extra at a D requires an earlier reversible first pair strictly
after this triple, and a previous partner in an actual old triple. -/
theorem dExcess (r : Rows C k S) (m : Mark C.now k t)
    (tr : Triple C.now k d a b) (p : Pair C.now t a b) (fb : Fresh C.now t b)
    (large : 300 < bill C S) :
    ∃ u y z, k < u ∧ u < t ∧ First C.now u a y ∧ Fresh C.now u y ∧
        Prior C.now u a y d z ∧ ∃ i, Mark C.now i u := by
  by_cases ex : ∃ q ∈ S, Extra C q
  · obtain ⟨q,hq,e⟩ := ex
    obtain ⟨src,dst,_⟩ := dDirection r hq m tr p fb
    obtain ⟨u,_,_,l,f,fy,mark,_⟩ :=
      (r.good hq).backing e.1 ((r.atSlot hq).symm ▸ m)
    have h := (r.good hq).extraPrior e f
    rw [r.atSlot hq,dst,src] at h
    exact ⟨u,q.y,q.r,h.1,l,dst ▸ f,fy,h.2,q.k,mark⟩
  · exact False.elim (Nat.not_le_of_lt large (oneOrdinary r
      (fun q hq e => ex ⟨q,hq,e⟩) m.1.opened
      (fun _ hq => (dDirection r hq m tr p fb).1)
      (fun _ hq => (dDirection r hq m tr p fb).2.1)))

/-- R can be exactly the set of previous partners satisfying the old
triple test or any finite superset. Only distinct labels are counted. -/
theorem markedDRefined (r : Rows C k S) (m : Mark C.now k t)
    (tr : Triple C.now k d a b) (p : Pair C.now t a b) (fb : Fresh C.now t b)
    (f : First C.now u a y) (R : Finset P)
    (cover : ∀ z, Prior C.now u a y d z → z ∈ R) :
    bill C S ≤ 300 + min (300 * R.card) 462 := by
  apply splitBill r
  · intro T _ h o
    exact oneOrdinary h o m.1.opened (fun _ hz => (dDirection h hz m tr p fb).1)
      (fun _ hz => (dDirection h hz m tr p fb).2.1)
  · intro T _ h e
    exact priorCount h e (fun _ hz => (dDirection h hz m tr p fb).2.1)
      f (fun _ hz => (dDirection h hz m tr p fb).1) R cover

/-- All lines are simultaneously available. "Other D" only needs one
fresh closer. Supplementary uses the U-closing hypothesis without a mark. -/
theorem chargeTable (r : Rows C k S) (tr : WasTriple C.now k) :
    (Closed C.now k → (∀ a, C.now k a → ¬Fresh C.now k a) → bill C S ≤ 800) ∧
    (Closed C.now k → bill C S ≤ 1262) ∧
    (∀ t, Mark C.now k t → UU C.now t → bill C S = 0) ∧
    (∀ t, Closes C.now k t → UU C.now t → bill C S ≤ 600) ∧
    (∀ t d a b, Mark C.now k t → Triple C.now k d a b → Pair C.now t a b →
       Fresh C.now t b → bill C S ≤ 762) ∧
    (∀ t a b, Closes C.now k t → Pair C.now t a b → Fresh C.now t b → bill C S ≤ 2124) ∧
    (∀ t a b, Closes C.now k t → Pair C.now t a b → ¬Fresh C.now t a →
       Fresh C.now t b → ¬DD C.now t → bill C S ≤ 1662) ∧
    (¬Closed C.now k → bill C S ≤ 2724) :=
  ⟨closedOld r,closedFree r,fun _ => markedU r,fun _ => supplementary r,
   fun _ _ _ _ => markedD r,fun _ _ _ => oneFreshCost r,fun _ _ _ => noDCost r,
   fun op => openCost r op tr⟩

#print axioms chargeTable
#print axioms dExcess
#print axioms markedDRefined
#print axioms markedDFree
end
end Aloha.Time
