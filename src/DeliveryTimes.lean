import PathFunding

/-! Charges at the first and second delivery of an old triple. The
identity of the third member is needed when inverting an insertion. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j k t u T : ℕ} {a b c d x y z : P}

def FirstDue (H : History P) (k t : ℕ) :=
  WasTriple H k ∧ ∃ x, Delivery H k t x

structure LastOut (H : History P) (k t : ℕ) (a b c : P) : Prop where
  tr : Triple H k a b c
  prior : ∃ i, Second H k i t a b
  left : ¬Delivered H t c

def SecondDue (H : History P) (k t : ℕ) := ∃ a b c, LastOut H k t a b c

theorem FirstDue.unique (f : FirstDue H k t) (g : FirstDue H k u) : t = u := by
  obtain ⟨_,_,p⟩ := f
  obtain ⟨_,_,q⟩ := g
  exact (p.unique q).1

theorem FirstDue.lt (f : FirstDue H k t) : k < t := by
  obtain ⟨_,_,p⟩ := f
  exact p.old

theorem LastOut.single (p : LastOut H k t a b c) : Single H t b := by
  obtain ⟨_,q⟩ := p.prior
  exact q.second

theorem LastOut.earlier (p : LastOut H k t a b c) : Delivered H t a := by
  obtain ⟨i,q⟩ := p.prior
  exact ⟨i,q.earlier,q.first⟩

theorem LastOut.ends (p : LastOut H k t a b c) (h : t < u)
    (e : H k x) (q : ¬Delivered H u x) : x = c := by
  obtain ⟨i,r⟩ := p.prior
  rcases (p.tr.mem x).mp e with rfl|rfl|f
  · exact False.elim (q ⟨i,r.earlier.trans h,r.first⟩)
  · exact False.elim (q ⟨t,h,r.second⟩)
  exact f

theorem LastOut.latest (p : LastOut H k t a b c) (q : LastOut H k u x y z)
    (l : Legal H) : u ≤ t := by
  by_contra! h
  have e := p.ends h q.tr.mid (l.remaining q.single.hit)
  have f := p.ends h q.tr.right q.left
  exact q.tr.bc (e.trans f.symm)

theorem LastOut.unique (p : LastOut H k t a b c) (q : LastOut H k t x y z) :
    a = x ∧ b = y ∧ c = z := by
  obtain rfl := p.single.unique q.single
  have e : a = x := by
    rcases (q.tr.mem a).mp p.tr.left with e|e|e
    · exact e
    · exact False.elim (p.tr.ab e)
    exact False.elim (q.left (e ▸ p.earlier))
  subst x
  exact ⟨rfl,rfl,p.tr.cycle.cycle.first q.tr.cycle.cycle⟩

theorem SecondDue.unique (f : SecondDue H k t) (g : SecondDue H k u) (l : Legal H) :
    t = u := by
  obtain ⟨_,_,_,p⟩ := f
  obtain ⟨_,_,_,q⟩ := g
  exact le_antisymm (q.latest p l) (p.latest q l)

theorem SecondDue.lt (f : SecondDue H k t) : k < t := by
  obtain ⟨_,_,_,p⟩ := f
  obtain ⟨_,q⟩ := p.prior
  exact q.old.trans q.earlier

theorem SecondDue.eligible (f : SecondDue H k t) : WasTriple H k ∧ Survivor H k := by
  obtain ⟨a,b,c,p⟩ := f
  obtain ⟨i,q⟩ := p.prior
  exact ⟨q.tr,i,t,a,b,q⟩

/-- Uniform allowance for every eligible triple. Overestimation is safe
here because the complete allowance is funded by the pathwise inequality. -/
def due (E : ℕ → ℕ → Prop) (r : ℝ) (t : ℕ) :=
  ∑ k ∈ range t, if E k t then r else 0

def firstCost (H : History P) (t : ℕ) := due (FirstDue H) gamma t
def secondCost (H : History P) (t : ℕ) := due (SecondDue H) (solo/rad) t

theorem due_sum (H : History P) (E : ℕ → ℕ → Prop) {r : ℝ} (B : ℕ → ℝ)
    (old : ∀ ⦃k t⦄, E k t → k < t ∧ WasTriple H k)
    (once : ∀ ⦃k t u⦄, E k t → E k u → t = u)
    (pos : ∀ k, 0 ≤ B k) (pay : ∀ ⦃k t⦄, E k t → r ≤ B k) (T : ℕ) :
    ∑ t ∈ range T, due E r t ≤ ∑ k ∈ slots H T, B k := by
  have e : ∀ t ∈ range T, due E r t =
      ∑ k ∈ slots H T, if E k t then r else 0 := by
    intro t l
    have eq : ((range t).filter fun k => E k t) = ((slots H T).filter fun k => E k t) := by
      ext k
      simp only [mem_filter,mem_range,slots]
      exact ⟨fun p => ⟨⟨p.1.trans (mem_range.mp l),(old p.2).2⟩,p.2⟩,
        fun p => ⟨(old p.2).1,p.2⟩⟩
    rw [due,← sum_filter,← sum_filter,eq]
  rw [sum_congr rfl e,sum_comm]
  apply sum_le_sum
  intro k _
  by_cases z : ∃ t, t < T ∧ E k t
  · obtain ⟨t,h,p⟩ := z
    rw [sum_eq_single_of_mem t (mem_range.mpr h),if_pos p]
    · exact pay p
    exact fun _ _ n => if_neg (fun q => n (once q p))
  rw [sum_eq_zero (fun t m => if_neg (fun q => z ⟨t,mem_range.mp m,q⟩))]
  exact pos k

theorem first_funded (H : History P) (T : ℕ) :
    ∑ t ∈ range T, firstCost H t ≤ ∑ k ∈ slots H T, specialFee H k := by
  apply due_sum H (FirstDue H) (specialFee H) (fun _ _ h => ⟨h.lt,h.1⟩)
    (fun _ _ _ a b => a.unique b)
  · intro k
    unfold specialFee
    split <;> norm_num [gamma]
  rintro k t ⟨_,a,p⟩
  exact le_of_eq (if_pos (show SpecialDelivery H k from ⟨t,a,p⟩)).symm

theorem second_funded (l : Legal H) (T : ℕ) :
    ∑ t ∈ range T, secondCost H t ≤ ∑ k ∈ slots H T, soloFee H k := by
  apply due_sum H (SecondDue H) (soloFee H) (fun _ _ h => ⟨h.lt,h.eligible.1⟩)
    (fun _ _ _ a b => a.unique b l)
  · intro k
    unfold soloFee
    split <;> norm_num [solo,rad]
  exact fun _ _ h => le_of_eq (if_pos h.eligible.2).symm

def fundedCost [Fintype P] (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  adjustment H A t - firstCost H t - secondCost H t

theorem time_funding [Fintype P] {C : Scene P} (leg : Legal C.now)
    (S : Finset (Ticket P)) (inc : ∀ q ∈ S, Incidence C q)
    (lim : ∀ q ∈ S, q.s < T) (A : ℕ → ℝ) :
    (∑ q ∈ S, amount (price C q)) ≤ ∑ t ∈ range T, fundedCost C.now A t := by
  simp only [fundedCost,sum_sub_distrib]
  linarith only [first_funded C.now T,second_funded leg T,actual_funding leg S inc lim A]

#print axioms LastOut.unique
#print axioms time_funding
end
end Aloha.Time
