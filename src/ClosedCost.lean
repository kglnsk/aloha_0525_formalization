import Counting

/-! The 8/3 bound on closed triples is a joint bound at the unique
inverse sample of the third member. Four full units would be too many. -/
namespace Aloha.Time
open Classical Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {k t : Nat}
  {S : Finset (Ticket P)} {q w : Ticket P} {a b d x y : P}

theorem Triple.rest (tr : Triple H k d x y) (ha : H k a) (hb : H k b)
    (ab : a ≠ b) (da : d ≠ a) (db : d ≠ b) : Same x y a b := by
  have := (tr.mem a).mp ha
  have := (tr.mem b).mp hb
  unfold Same
  grind

theorem Triple.only (tr : Triple H k d x y) (ha : H k a) (hb : H k b)
    (ab : a ≠ b) (da : d ≠ a) (db : d ≠ b) {z : P} (hz : H k z)
    (za : z ≠ a) (zb : z ≠ b) : z = d := by
  have := tr.rest ha hb ab da db
  have := (tr.mem z).mp hz
  unfold Same at *
  grind

theorem Same.trans {c e : P} (r : Same x y a b) (h : Same c e a b) : Same x y c e := by
  unfold Same at *
  grind

theorem closedOrdinary (r : Rows C k S) (o : Ordinary C S) (cl : Closed C.now k) :
    bill C S ≤ 800 := by
  by_cases small : S.card ≤ 2
  · exact (billLe small (fun z _ => fullPrice C z)).trans (by decide)
  obtain ⟨t,l,a,b,ha,hb,p⟩ := cl
  have exc : ∀ z ∈ S, through C z ≠ a ∧ through C z ≠ b := by
    intro z hz
    have e := r.atSlot hz
    exact (r.good hz).sourceExcluded (o z hz) (by omega) p (e.symm ▸ ha) (e.symm ▸ hb)
  have same : ∀ z ∈ S, ∀ u ∈ S, through C z = through C u := by
    intro z hz u hu
    exact (r.tr hu).only ha hb p.ne (exc u hu).1 (exc u hu).2
      (r.source hz) (exc z hz).1 (exc z hz).2
  have faces : ∀ z ∈ S, Same z.x (third C z) a b :=
    fun z hz => (r.tr hz).rest ha hb p.ne (exc z hz).1 (exc z hz).2
  have rangeX : ∀ z ∈ S, z.x ∈ ({a,b} : Finset P) := by
    intro z hz
    have := faces z hz
    unfold Same at *
    simp only [mem_insert,mem_singleton]
    grind
  have large : ({a,b} : Finset P).card < S.card := lt_of_le_of_lt card_le_two (by omega)
  obtain ⟨q,hq,w,hw,ne,x⟩ := exists_ne_map_eq_of_card_lt_of_maps_to large
    (f := Ticket.x) (fun z hz => rangeX z hz)
  have actual := (r.good hq).ordinaryDouble (r.good hw) (o q hq) (o w hw) ne
    ((r.atSlot hq).trans (r.atSlot hw).symm) (same q hq w hw) x
  have sam : ∀ z ∈ S, ∀ u ∈ S, Sample z u := by
    intro z hz u hu
    exact (r.good hz).sameSample (r.good hu) ((r.good hz).ordinaryLead (o z hz))
      ((same z hz u hu).symm ▸ (r.good hu).ordinaryLead (o u hu))
  have prim : ∀ z ∈ S, ¬ Redirect C z := by
    intro z hz red
    exact actual.2 ((same q hq z hz).trans (red.eq.2.1.trans (sam q hq z hz).d.symm))
  have xy : ∀ z ∈ S, Same z.x z.y a b := by
    intro z hz
    rw [← (unredirected (prim z hz)).2.2]
    exact faces z hz
  have inj : ∀ z ∈ S, ∀ u ∈ S, z.p = u.p → z.x = u.x → z = u := by
    intro z hz u hu pt xt
    have := (xy z hz).trans (xy u hu)
    unfold Same at *
    exact (r.good hz).oneRequest (r.good hu) (sam z hz u hu) pt xt (by grind)
  have rangeP : ∀ z ∈ S, z.p ∈ ({q.p,q.z} : Finset P) := by
    intro z hz
    have := (sam z hz q hq).roles
    unfold Same at *
    simp only [mem_insert,mem_singleton]
    grind
  have diff : q.p ≠ w.p := fun h => ne (inj q hq w hw h x)
  have hasY : ∀ z ∈ S, Vertex C z z.y := by
    intro z hz
    by_contra nf
    have allX : ∀ u ∈ S, z.x = u.x := by
      intro u hu
      rcases (xy z hz).trans (xy u hu) with e|e
      · exact e.1
      · exact False.elim (nf (by rw [(sam z hz u hu).vert C,e.2]; exact (r.good hu).vx))
    have le := card_le_card_of_injOn Ticket.p
      (show Set.MapsTo Ticket.p (↑S : Set (Ticket P)) (↑({q.p,q.z} : Finset P) : Set P)
        from fun u hu => rangeP u hu)
      (fun u hu v hv e => inj u hu v hv e ((allX u hu).symm.trans (allX v hv)))
    exact small (le.trans card_le_two)
  have cheap : ∀ z ∈ S, price C z ≤ 200 := by
    intro z hz
    by_cases h : z.p = q.p
    · exact reducedPrice ((r.good hz).discount (r.good hw) (sam z hz w hw) (hasY z hz)
        (by rw [h]; exact diff) ((xy z hz).trans (xy w hw)))
    · exact reducedPrice ((r.good hz).discount (r.good hq) (sam z hz q hq) (hasY z hz)
        h ((xy z hz).trans (xy q hq)))
  let grid := ({q.p,q.z} : Finset P) ×ˢ ({a,b} : Finset P)
  have gridLe : grid.card ≤ 4 := by
    unfold grid
    rw [card_product]
    exact Nat.mul_le_mul card_le_two card_le_two
  have maps : Set.MapsTo (fun z : Ticket P => (z.p,z.x)) ↑S (↑grid : Set (P × P)) :=
    fun z hz => mem_product.mpr ⟨rangeP z hz,rangeX z hz⟩
  have le := card_le_card_of_injOn _ maps
    (fun z hz u hu e => inj z hz u hu (congrArg Prod.fst e) (congrArg Prod.snd e))
  exact billLe (le.trans gridLe) cheap

theorem closedExtras (r : Rows C k S) (e : Extras C S) (cl : Closed C.now k) :
    bill C S ≤ 462 := by
  obtain ⟨t,l,a,b,ha,hb,p⟩ := cl
  have exc : ∀ z ∈ S, z.x ≠ a ∧ z.x ≠ b := by
    intro z hz
    have f := (r.good hz).targetFresh (e z hz)
    rw [r.atSlot hz] at f
    exact ⟨fun eq => f l (eq.symm ▸ p),fun eq => f l (eq.symm ▸ p.flip)⟩
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    apply singleTarget r e (a := z.x)
    intro w hw
    exact (r.tr hz).cycle.only ha hb p.ne (exc z hz).1 (exc z hz).2
      (r.target hw) (exc w hw).1 (exc w hw).2
  · exact nothing (fun q hq => h ⟨q,hq⟩)

theorem closedOld (r : Rows C k S) (cl : Closed C.now k)
    (none : ∀ a, C.now k a → ¬Fresh C.now k a) : bill C S ≤ 800 := by
  apply closedOrdinary r _ cl
  intro q hq e
  exact none _ (r.target hq) (r.atSlot hq ▸ (r.good hq).targetFresh e)

theorem closedFree (r : Rows C k S) (cl : Closed C.now k) : bill C S ≤ 1262 :=
  splitBill (n := 800) (m := 462) r (fun _ _ h o => closedOrdinary h o cl)
    (fun _ _ h e => closedExtras h e cl)

#print axioms closedOld
#print axioms closedFree
end
end Aloha.Time
