import Allowance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Finite sums over arbitrary collections of actual requests. There is
no bound on the number of labels, query slots or splits. -/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {C : Scene P} {k t : Nat} {S T : Finset (Ticket P)}
  {q w : Ticket P} {a b d : P}

def bill (C : Scene P) (S : Finset (Ticket P)) := ∑ q ∈ S, price C q

def Rows (C : Scene P) (k : Nat) (S : Finset (Ticket P)) :=
  ∀ q ∈ S, Good C q ∧ slot C q = k

def Ordinary (C : Scene P) (S : Finset (Ticket P)) := ∀ q ∈ S, ¬Extra C q
def Extras (C : Scene P) (S : Finset (Ticket P)) := ∀ q ∈ S, Extra C q

theorem Rows.good (r : Rows C k S) (m : q ∈ S) : Good C q := (r q m).1
theorem Rows.atSlot (r : Rows C k S) (m : q ∈ S) : slot C q = k := (r q m).2
theorem Rows.sub (r : Rows C k S) (e : T ⊆ S) : Rows C k T := fun q h => r q (e h)
theorem Rows.tr (r : Rows C k S) (m : q ∈ S) :
    Triple C.now k (through C q) q.x (third C q) := r.atSlot m ▸ (r.good m).finalTriple
theorem Rows.source (r : Rows C k S) (m : q ∈ S) : C.now k (through C q) := (r.tr m).left
theorem Rows.target (r : Rows C k S) (m : q ∈ S) : C.now k q.x := (r.tr m).mid
theorem Rows.before (r : Rows C k S) (m : q ∈ S) (c : Closes C.now k t) : q.s < t :=
  (r.good m).finalSafe.before ((r.atSlot m).symm ▸ c)
theorem Rows.sourcePaired (r : Rows C k S) (m : q ∈ S) (c : Closes C.now k t) :
    ¬Fresh C.now t (through C q) :=
  (r.good m).finalSpent.notFresh (Nat.le_of_lt (r.before m c))

theorem splitBill {n m : Nat} (r : Rows C k S)
    (ord : ∀ T, T ⊆ S → Rows C k T → Ordinary C T → bill C T ≤ n)
    (ext : ∀ T, T ⊆ S → Rows C k T → Extras C T → bill C T ≤ m) :
    bill C S ≤ n + m := by
  let U := S.filter (Extra C)
  let V := S.filter (fun q => ¬ Extra C q)
  have he : U ⊆ S := filter_subset _ _
  have ho : V ⊆ S := filter_subset _ _
  have e := ext U he (r.sub he) (fun _ h => (mem_filter.mp h).2)
  have o := ord V ho (r.sub ho) (fun _ h => (mem_filter.mp h).2)
  have sum : bill C U + bill C V = bill C S := sum_filter_add_sum_filter_not S (Extra C) (price C)
  omega

theorem billLe {n m : Nat} (hc : S.card ≤ n) (hp : ∀ q ∈ S, price C q ≤ m) :
    bill C S ≤ n * m := by
  have b := S.sum_le_card_nsmul (price C) m hp
  change _ ≤ S.card * m at b
  exact b.trans (Nat.mul_le_mul_right m hc)

theorem nothing {n : Nat} (h : ∀ q ∈ S, False) : bill C S ≤ n := by
  have e : S = ∅ := by ext q; simp only [notMem_empty,iff_false]; exact h q
  simp [e,bill]

theorem fibers {α : Type} (f : Ticket P → α) (A : Finset α) {n m : Nat}
    (hc : A.card ≤ n) (hf : ∀ q ∈ S, f q ∈ A)
    (h : ∀ a T, T ⊆ S → (∀ q ∈ T, f q = a) → bill C T ≤ m) :
    bill C S ≤ n * m := by
  unfold bill
  rw [← sum_fiberwise_of_maps_to hf (price C)]
  have l := A.sum_le_card_nsmul (fun a => bill C (S.filter fun q => f q = a)) m
    (fun a _ => h a _ (filter_subset _ _) (fun _ q => (mem_filter.mp q).2))
  change _ ≤ A.card * m at l
  exact l.trans (Nat.mul_le_mul_right _ hc)

theorem singleTarget (r : Rows C k S) (e : Extras C S) (x : ∀ q ∈ S, q.x = a) :
    bill C S ≤ 462 := by
  by_cases sm : S.card ≤ 1
  · exact (billLe sm (fun q _ => fullPrice C q)).trans (by decide)
  obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨w,hw,n⟩ := exists_mem_ne (by omega : 1 < S.card) q
  have sub : S ⊆ {q,w} := by
    intro z hz
    have := (r.good hq).twoRedirects (r.good hw) (r.good hz)
      (e q hq).1 (e w hw).1 (e z hz).1 ((x q hq).trans (x w hw).symm)
      ((x q hq).trans (x z hz).symm)
    simp only [mem_insert,mem_singleton]
    grind
  have prices := (r.good hq).extraPair (r.good hw) (e q hq) (e w hw)
    ((x q hq).trans (x w hw).symm) n.symm
  have bound := sum_le_sum_of_subset (f := price C) sub
  rw [sum_pair n.symm] at bound
  unfold bill
  omega

theorem priorCount (r : Rows C k S) (e : Extras C S) (x : ∀ q ∈ S, q.x = a)
    (f : First C.now t a b) (y : ∀ q ∈ S, through C q = d)
    (R : Finset P) (cover : ∀ z, Prior C.now t a b d z → z ∈ R) :
    bill C S ≤ min (300 * R.card) 462 := by
  refine le_min ?_ (singleTarget r e x)
  have map : Set.MapsTo Ticket.r (↑S : Set (Ticket P)) (↑R : Set P) := by
    intro q hq
    have h := (r.good hq).extraPrior (e q hq) (a := b) ((x q hq).symm ▸ f)
    rw [x q hq,y q hq] at h
    exact cover _ h.2
  have inj : Set.InjOn Ticket.r (↑S : Set (Ticket P)) := by
    intro q hq w hw eq
    exact (r.good hq).onePerFront (r.good hw) (e q hq).1 (e w hw).1
      ((x q hq).trans (x w hw).symm) eq
  rw [Nat.mul_comm]
  exact billLe (card_le_card_of_injOn _ map inj) (fun q _ => fullPrice C q)

/-- Earliest split with an extra excludes its source from all targets,
including in the case of simultaneous splits. -/
theorem untargeted (r : Rows C k S) (e : Extras C S) (ne : S.Nonempty) :
    ∃ q ∈ S, ∀ w ∈ S, w.x ≠ through C q := by
  obtain ⟨q,hq,l⟩ := S.exists_min_image Ticket.s ne
  refine ⟨q,hq,?_⟩
  intro w hw eq
  have f := ((r.good hw).freshTarget (e w hw).1).mono (l w hw)
  exact (r.good hq).finalSpent.notFresh (Nat.le_refl _) (eq ▸ f)

theorem extraAll (r : Rows C k S) (e : Extras C S) : bill C S ≤ 924 := by
  by_cases h : S.Nonempty
  · obtain ⟨q,hq,never⟩ := untargeted r e h
    apply fibers Ticket.x {q.x, third C q} card_le_two (m := 462)
    · intro w hw
      have := ((r.tr hq).mem w.x).mp (r.target hw)
      simpa using this.resolve_left (never w hw)
    · intro a T sub x
      exact singleTarget (r.sub sub) (fun w hw => e w (sub hw)) x
  · exact nothing (fun q hq => h ⟨q,hq⟩)

theorem extraExcept (r : Rows C k S) (e : Extras C S) (ha : C.now k a)
    (no : ∀ q ∈ S, through C q ≠ a ∧ q.x ≠ a) : bill C S ≤ 462 := by
  by_cases h : S.Nonempty
  · obtain ⟨q,hq,never⟩ := untargeted r e h
    have tr := r.tr hq
    have := (tr.mem a).mp ha
    have := no q hq
    apply singleTarget r e (a := q.x)
    intro w hw
    have := (tr.mem w.x).mp (r.target hw)
    have := never w hw
    have := no w hw
    grind
  · exact nothing (fun q hq => h ⟨q,hq⟩)

theorem noDouble (r : Rows C k S) (o : Ordinary C S) (op : ¬Closed C.now k)
    (hq : q ∈ S) (hw : w ∈ S) (a : through C q = through C w) (x : q.x = w.x) : q = w := by
  by_contra n
  have h := (r.good hq).ordinaryDouble (r.good hw) (o q hq) (o w hw) n
    ((r.atSlot hq).trans (r.atSlot hw).symm) a x
  exact op (r.atSlot hq ▸ h.1)

theorem oneOrdinary (r : Rows C k S) (o : Ordinary C S) (op : ¬ Closed C.now k)
    (src : ∀ q ∈ S, through C q = a) (dst : ∀ q ∈ S, q.x = b) :
    bill C S ≤ 300 := by
  have bound : S.card ≤ 1 := card_le_one.mpr (fun q hq w hw => noDouble r o op hq hw
    ((src q hq).trans (src w hw).symm) ((dst q hq).trans (dst w hw).symm))
  exact billLe bound (fun q _ => fullPrice C q)

theorem oneSource (r : Rows C k S) (o : Ordinary C S) (op : ¬ Closed C.now k)
    (src : ∀ q ∈ S, through C q = a) : bill C S ≤ 600 := by
  by_cases h : S.Nonempty
  · obtain ⟨q,hq⟩ := h
    apply fibers Ticket.x {q.x,third C q} card_le_two (m := 300)
    · intro w hw
      have n : w.x ≠ through C q := by
        rw [src q hq,← src w hw]
        exact (r.tr hw).ab.symm
      simpa using (((r.tr hq).mem w.x).mp (r.target hw)).resolve_left n
    · intro b T sub x
      exact oneOrdinary (r.sub sub) (fun w hw => o w (sub hw)) op
        (fun w hw => src w (sub hw)) x
  · exact nothing (fun q hq => h ⟨q,hq⟩)

theorem sourceBudget {n : Nat} (r : Rows C k S) (o : Ordinary C S) (op : ¬ Closed C.now k)
    (A : Finset P) (hc : A.card ≤ n) (inc : ∀ q ∈ S, through C q ∈ A) :
    bill C S ≤ n * 600 := by
  apply fibers (through C) A hc inc
  intro a T sub x
  exact oneSource (r.sub sub) (fun q hq => o q (sub hq)) op x

theorem ordinaryAll (r : Rows C k S) (o : Ordinary C S) (op : ¬ Closed C.now k)
    (tr : WasTriple C.now k) : bill C S ≤ 1800 := by
  obtain ⟨a,b,c,h⟩ := tr
  apply sourceBudget (n := 3) r o op {a,b,c}
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  · intro q hq
    simpa using (h.mem _).mp (r.source hq)

theorem ordinaryExcept (r : Rows C k S) (o : Ordinary C S) (op : ¬ Closed C.now k)
    (ha : C.now k a) (no : ∀ q ∈ S, through C q ≠ a) : bill C S ≤ 1200 := by
  by_cases h : S.Nonempty
  · obtain ⟨q,hq⟩ := h
    have tr := r.tr hq
    have := no q hq
    by_cases eq : a = q.x
    · apply sourceBudget r o op {through C q,third C q} card_le_two
      intro w hw
      have := (tr.mem _).mp (r.source hw)
      have := no w hw
      simp only [mem_insert,mem_singleton]
      grind
    · apply sourceBudget r o op {through C q,q.x} card_le_two
      intro w hw
      have := (tr.mem a).mp ha
      have := (tr.mem _).mp (r.source hw)
      have := no w hw
      simp only [mem_insert,mem_singleton]
      grind
  · exact nothing (fun q hq => h ⟨q,hq⟩)

#print axioms singleTarget
#print axioms priorCount
#print axioms extraAll
#print axioms ordinaryAll
end
end Aloha.Time
