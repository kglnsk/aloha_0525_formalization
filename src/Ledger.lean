import Reserve
import Survivor
/-!
Pathwise accounting in real units. Net withdrawal = gross
withdrawal minus the final deposit. Zero is also allowed on any triple.
Allowances for the two delivery events are deliberately taken in full.
-/
namespace Aloha.Time
open Classical Price Finset
noncomputable section
variable {P : Type} {H : History P} {C : Scene P} {k t T : Nat} {A : Nat → ℝ}
  {S : Finset (Ticket P)} {x v y d : P} {w : ℝ}

def allocation (H : History P) (A : Nat → ℝ) (k : Nat) : ℝ :=
  if Closed H k then (if AnyFresh H k then cfree else cold) else
  if Discount H k then initial (A k) else if AnyFresh H k then beta + mu else beta

def specialFee (H : History P) (k : Nat) := if SpecialDelivery H k then gamma else 0
def soloFee (H : History P) (k : Nat) := if Survivor H k then solo / rad else 0

def dNet (H : History P) (A : Nat → ℝ) (k t : Nat) (d : P) :=
  if Fresh H t d then
    if Delivered H t d then beta - gamma else rho - max (rho - initial (A k)) 0
  else rho

inductive Entry (H : History P) (A : Nat → ℝ) (T : Nat) (k : Nat) : ℝ → Prop where
  | none : Entry H A T k 0
  | markedU {t : Nat} : t < T → Mark H k t → UU H t → Entry H A T k beta
  | supplementary {t : Nat} : t < T → Closes H k t → UU H t → Entry H A T k beta'
  | ordinary {t : Nat} {x v : P} : t < T → Closes H k t → Pair H t x v → ¬Fresh H t x →
      Fresh H t v → ¬DD H t → Entry H A T k win
  | joining {t : Nat} {x v : P} : t < T → Closes H k t → Pair H t x v → Joins H t x v →
      Entry H A T k (2*J)
  | markedD {t : Nat} {x v d : P} : t < T → DClose H k t x v d → Entry H A T k (dNet H A k t d)

def debt (C : Scene P) (A : Nat → ℝ) (k : Nat) (S : Finset (Ticket P)) (w : ℝ) :=
  amount (bill C S) + specialFee C.now k + soloFee C.now k + w - allocation C.now A k

theorem allocationOpen (op : ¬ Closed H k) (A : Nat → ℝ) : beta ≤ allocation H A k := by
  rw [allocation,if_neg op]
  split
  · exact (initial_range _).1
  · split
    · linarith [mupos]
    · exact le_rfl

theorem allocationDisc (op : ¬ Closed H k) (di : Discount H k) (A : Nat → ℝ) :
    allocation H A k = initial (A k) := by rw [allocation,if_neg op,if_pos di]

theorem specialFee_le (H : History P) (k : Nat) : specialFee H k ≤ gamma := by
  unfold specialFee
  split
  · exact le_rfl
  · exact gammapos.le

theorem Closes.noSolo (h : Closes H k t) (l : Legal H) : soloFee H k = 0 := by
  apply if_neg
  rintro ⟨_,_,_,_,s⟩
  exact s.neverCloses l t h.now

theorem Joins.noD (h : Joins H t x v) (p : Pair H t x v) : ¬ DD H t := by
  obtain ⟨i,j,a,b,f,g,u,w,_⟩ := h
  rintro ⟨y,d,o,_,k⟩
  have := p.same o
  have := Reversible.notFresh (show Reversible H t x from ⟨i,a,f,u⟩)
  have := Reversible.notFresh (show Reversible H t v from ⟨j,b,g,w⟩)
  grind

theorem Entry.companion {j : Nat} (e : Entry H A T j w)
    (h : DClose H k t x v d) (c : Closes H j t) (n : j ≠ k) : w = 0 := by
  cases e with
  | none => rfl
  | markedU _ m free =>
    have := m.1.unique c
    exact False.elim (h.dd.notUU (this ▸ free))
  | supplementary _ cl free =>
    have := cl.unique c
    exact False.elim (h.dd.notUU (this ▸ free))
  | ordinary _ cl _ _ _ nd =>
    have := cl.unique c
    exact False.elim (nd (this.symm ▸ h.dd))
  | joining _ cl p jn =>
    have := cl.unique c
    exact False.elim (jn.noD p (this.symm ▸ h.dd))
  | markedD _ q =>
    have := q.cl.unique c
    exact False.elim (n (h.dd.unique (this ▸ q.mark) h.mark))

theorem companionSlack {j : Nat} (h : DClose C.now k t x v d) (leg : Legal C.now)
    (r : Rows C j S) (e : Entry C.now A T j w)
    (cl : Closes C.now j t) (n : j ≠ k) : debt C A j S w ≤ -nu := by
  have pay := amount_mono (oneFreshCost r cl h.pair h.free)
  rw [debt,e.companion h cl n,cl.noSolo leg]
  have fee := specialFee_le C.now j
  have alloc := allocationOpen cl.opened A
  have enough : amount 2124 + gamma + nu ≤ beta := by
    norm_num [amount,gamma,nu,J,phi,xi,delta,beta]
  linarith

theorem noWithdrawal (r : Rows C k S) (leg : Legal C.now) (tr : WasTriple C.now k)
    (same : ∀ q ∈ S, MatchingSingles C q) (A : Nat → ℝ) : debt C A k S 0 ≤ 0 := by
  unfold debt
  by_cases sv : Survivor C.now k
  · obtain ⟨zero,no,di,never⟩ := survivorUnused r leg same sv
    have op : ¬Closed C.now k := fun ⟨j,_,h⟩ => never j h
    rw [zero,amount_zero,specialFee,if_neg no,soloFee,if_pos sv]
    have := allocationOpen op A
    have : solo/rad ≤ beta := by norm_num [solo,rad,beta]
    linarith
  rw [soloFee,if_neg sv]
  by_cases sd : SpecialDelivery C.now k
  · have op : ¬Closed C.now k := by obtain ⟨_,_,h⟩ := sd; exact h.opened
    have pay := amount_mono (deliveryCost r leg sd)
    have enough : amount 2124 + gamma ≤ beta := by norm_num [amount,J,xi,delta,gamma,beta]
    linarith [allocationOpen op A,specialFee_le C.now k]
  rw [specialFee,if_neg sd]
  by_cases cl : Closed C.now k
  · rw [allocation,if_pos cl]
    split
    · have pay := amount_mono (closedFree r cl)
      linarith [allocations.2.1]
    · rename_i h
      have pay := amount_mono (closedOld r cl (fun a ha f => h ⟨a,ha,f⟩))
      linarith [allocations.1]
  · have pay := amount_mono (openCost r cl tr)
    have enough : amount 2724 ≤ beta := by norm_num [amount,J,xi,delta,beta]
    linarith [allocationOpen cl A]

theorem debtU (r : Rows C k S) (leg : Legal C.now) (m : Mark C.now k t)
    (f : UU C.now t) (A : Nat → ℝ) : debt C A k S beta ≤ 0 := by
  have no : ¬SpecialDelivery C.now k := by
    rintro ⟨_,_,h⟩
    exact h.noU leg m.1 f
  rw [debt,markedU r m f,amount_zero,m.1.noSolo leg,specialFee,if_neg no]
  linarith [allocationOpen m.1.opened A]

theorem debtSupplement (r : Rows C k S) (leg : Legal C.now) (cl : Closes C.now k t)
    (f : UU C.now t) (A : Nat → ℝ) : debt C A k S beta' ≤ 0 := by
  have no : ¬SpecialDelivery C.now k := by
    rintro ⟨_,_,h⟩
    exact h.noU leg cl f
  rw [debt,cl.noSolo leg,specialFee,if_neg no,beta']
  linarith [amount_mono (supplementary r cl f),allocations.2.2.1,allocationOpen cl.opened A]

theorem debtNoD (r : Rows C k S) (leg : Legal C.now) (cl : Closes C.now k t)
    (p : Pair C.now t x v) (nx : ¬Fresh C.now t x) (fv : Fresh C.now t v)
    (nd : ¬DD C.now t) (A : Nat → ℝ) : debt C A k S win ≤ 0 := by
  rw [debt,cl.noSolo leg]
  have a := allocationOpen cl.opened A
  by_cases jj : SpecialDelivery C.now k
  · have pay := amount_mono (deliveryNoD r leg jj cl p nx fv nd)
    have enough : amount 600 + gamma + win ≤ beta := by
      norm_num [amount,gamma,win,J,xi,delta,phi,beta]
    linarith [specialFee_le C.now k]
  · rw [specialFee,if_neg jj]
    have pay := amount_mono (noDCost r cl p nx fv nd)
    have enough : amount 1662 + win = beta := by norm_num [amount,win,J,xi,delta,phi,beta]
    linarith

theorem debtJoining (r : Rows C k S) (leg : Legal C.now) (cl : Closes C.now k t)
    (p : Pair C.now t x v) (j : Joins C.now t x v) (A : Nat → ℝ) :
    debt C A k S (2*J) ≤ 0 := by
  rw [debt,cl.noSolo leg]
  have pay := amount_mono (joinCost r cl p j)
  have enough : amount 1524 + gamma + 2*J ≤ beta := by
    norm_num [amount,gamma,J,xi,delta,beta]
  linarith [specialFee_le C.now k,allocationOpen cl.opened A]

theorem debtDFree (r : Rows C k S) (leg : Legal C.now) (h : DClose C.now k t x v d)
    (fd : Fresh C.now t d) (A : Nat → ℝ) : debt C A k S (dNet C.now A k t d) ≤ 0 := by
  have disc := h.discounted.mpr (.inr (fd.mono (le_of_lt h.cl.lt)))
  rw [debt,h.cl.noSolo leg,markedDFree r h.mark h.tr h.pair h.free fd,amount_zero,
      allocationDisc h.cl.opened disc,dNet,if_pos fd]
  split
  · linarith [specialFee_le C.now k,(initial_range (A k)).1]
  · rename_i n
    have no : ¬SpecialDelivery C.now k := fun j => n (h.noSpecial leg j).2
    rw [specialFee,if_neg no]
    linarith [le_max_left (rho-initial (A k)) 0]

variable [Fintype P]
theorem DClose.basicFunds (h : DClose H k t x v d) (leg : Legal H)
    (lt : t < T) (fd : ¬Fresh H t d) (A : Nat → ℝ) :
    rho + J ≤ allocation H A k + reserve H A T v := by
  by_cases di : Discount H k
  · rw [allocationDisc h.cl.opened di]
    have cover := discountedCover (a := A k) nupos.le
    linarith [h.useReserve leg lt di fd A]
  · have b : AnyFresh H k := ⟨v,h.tr.right,h.freeAtBirth⟩
    rw [allocation,if_neg h.cl.opened,if_neg di,if_pos b]
    linarith [rhoJ,reserve_nonneg H A T v]

theorem debtDPaired (r : Rows C k S) (leg : Legal C.now) (h : DClose C.now k t x v d)
    (fd : ¬Fresh C.now t d) (lt : t < T) (A : Nat → ℝ) :
    debt C A k S (dNet C.now A k t d) ≤ reserve C.now A T v + nu ∧
    ((∀ i, Closes C.now i t → i = k) →
      debt C A k S (dNet C.now A k t d) ≤ reserve C.now A T v) := by
  have jj : ¬SpecialDelivery C.now k := fun j => fd (h.noSpecial leg j).1
  have funds := h.basicFunds leg lt fd A
  simp only [debt,h.cl.noSolo leg,dNet,if_neg fd,specialFee,if_neg jj]
  constructor
  · have pay := amount_mono (markedD r h.mark h.tr h.pair h.free)
    have lim : amount 762 = J + nu := by norm_num [amount,nu,J,xi,delta,phi]
    linarith
  intro only
  by_cases cheap : bill C S ≤ 300
  · linarith [amount_mono cheap,amount_300]
  · obtain ⟨disc,pay⟩ := h.useBonus leg lt r only (by omega) A
    rw [allocationDisc h.cl.opened disc]
    linarith

/-- All positive deficits are on the unique D of their closing slot. -/
theorem deficit (r : Rows C k S) (leg : Legal C.now) (tr : WasTriple C.now k)
    (same : ∀ q ∈ S, MatchingSingles C q) (en : Entry C.now A T k w)
    (pos : 0 < debt C A k S w) :
    ∃ t x v d, DClose C.now k t x v d ∧ t < T ∧
      debt C A k S w ≤ reserve C.now A T v + nu ∧
      ((∀ i, Closes C.now i t → i = k) → debt C A k S w ≤ reserve C.now A T v) := by
  cases en with
  | none => exact False.elim ((not_le.mpr pos) (noWithdrawal r leg tr same A))
  | markedU _ m h => exact False.elim ((not_le.mpr pos) (debtU r leg m h A))
  | supplementary _ c h => exact False.elim ((not_le.mpr pos) (debtSupplement r leg c h A))
  | ordinary _ c p n f nd => exact False.elim ((not_le.mpr pos) (debtNoD r leg c p n f nd A))
  | joining _ c p j => exact False.elim ((not_le.mpr pos) (debtJoining r leg c p j A))
  | @markedD t x v d l h =>
    by_cases f : Fresh C.now t d
    · exact False.elim ((not_le.mpr pos) (debtDFree r leg h f A))
    · exact ⟨t,x,v,d,h,l,debtDPaired r leg h f l A⟩

#print axioms companionSlack
#print axioms deficit
end
end Aloha.Time
