import Offers
import Rates
import Mathlib.Data.Fintype.Basic

/-! Running maximum, including its initial zero, and actual reserve
increases. P may have any finite cardinality. -/
namespace Aloha.Time
open Classical Finset Price
noncomputable section
variable {P : Type} [Fintype P]
  {H : History P} {C : Scene P} {A : Nat → ℝ} {k t u T : Nat}
  {S : Finset (Ticket P)} {x v y d z : P}

def partners (H : History P) (u : Nat) (x y d : P) :=
  Finset.univ.filter fun z => Prior H u x y d z

def offerValue (H : History P) (A : Nat → ℝ) (k u : Nat) (x y v d : P) :=
  mu * f (A k) + if Boost H k u x y v then
    bonus (partners H u x y d).card * f2 (A k) else 0

def offers (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) : Set ℝ :=
  {b | b = 0 ∨ ∃ k u x y d, u < T ∧ Offer H k u x y v d ∧ ¬Delivered H u v ∧
                               b = offerValue H A k u x y v d}

def reserve (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) := sSup (offers H A T v)

theorem offerBounds : mu * f (A k) ≤ offerValue H A k u x y v d ∧
    offerValue H A k u x y v d ≤ mu + nu := by
  have pm := mupos
  have pn := nupos
  have mf : mu * f (A k) ≤ mu := by
    simpa using mul_le_mul_of_nonneg_left (f_range (A k)).2 pm.le
  unfold offerValue
  split
  · have ⟨l,r⟩ := bonus_range (partners H u x y d).card
    have g := f2_range (A k)
    have h := mul_nonneg l g.1
    have a := mul_le_mul r g.2 g.1 pn.le
    constructor <;> linarith
  · constructor <;> linarith

theorem offerUpper {b : ℝ} (h : b ∈ offers H A T v) : b ≤ mu + nu := by
  rcases h with e|⟨k,u,x,y,d,_,_,_,e⟩
  · linarith [mupos,nupos]
  · rw [e]
    exact offerBounds.2

theorem offer_bdd (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) :
    BddAbove (offers H A T v) := ⟨mu+nu,fun _ h => offerUpper h⟩

theorem reserve_mem {b : ℝ} (h : b ∈ offers H A T v) : b ≤ reserve H A T v :=
  le_csSup (offer_bdd _ _ _ _) h

theorem reserve_nonneg (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) :
    0 ≤ reserve H A T v := reserve_mem (.inl rfl)

theorem reserve_upper (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) :
    reserve H A T v ≤ mu + nu :=
  csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => offerUpper h)

theorem reserve_mono (e : t ≤ T) : reserve H A t v ≤ reserve H A T v := by
  apply csSup_le (show (offers H A t v).Nonempty from ⟨0,Or.inl rfl⟩)
  intro b h
  apply reserve_mem
  rcases h with h|⟨k,u,x,y,d,l,o,n,h⟩
  · exact .inl h
  · exact .inr ⟨k,u,x,y,d,lt_of_lt_of_le l e,o,n,h⟩

@[simp] theorem reserve_zero (H : History P) (A : Nat → ℝ) (v : P) :
    reserve H A 0 v = 0 := by
  apply le_antisymm _ (reserve_nonneg _ _ _ _)
  apply csSup_le (show (offers H A 0 v).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro b (e|⟨k,u,x,y,d,l,_⟩)
  · exact le_of_eq e
  · omega

def increase (H : History P) (A : Nat → ℝ) (t : Nat) (v : P) :=
  reserve H A (t+1) v - reserve H A t v

theorem increases (H : History P) (A : Nat → ℝ) (T : Nat) (v : P) :
    ∑ t ∈ range T, increase H A t v = reserve H A T v := by
  unfold increase
  rw [sum_range_sub (fun t => reserve H A t v),reserve_zero,sub_zero]

theorem Offer.applied (h : Offer H k u x y v d) (l : u < T) (n : ¬Delivered H u v)
    (A : Nat → ℝ) : offerValue H A k u x y v d ≤ reserve H A T v :=
  reserve_mem (.inr ⟨k,u,x,y,d,l,h,n,rfl⟩)

omit [Fintype P] in
theorem DClose.pending (h : DClose H k t x v d) (leg : Legal H) (l : u < t) :
    ¬Delivered H u v := by
  rintro ⟨i,a,b⟩
  exact leg b (lt_trans a l) h.pair.right

theorem DClose.useReserve (h : DClose H k t x v d) (leg : Legal H) (lt : t < T)
    (disc : Discount H k) (fd : ¬Fresh H t d) (A : Nat → ℝ) :
    mu * f (A k) ≤ reserve H A T v := by
  obtain ⟨u,a,b,z,l,o⟩ := h.laterOffer disc fd
  exact offerBounds.1.trans (o.applied (lt_trans l lt) (h.pending leg l) A)

theorem DClose.useBonus (h : DClose C.now k t x v d)
    (leg : Legal C.now) (lt : t < T) (r : Rows C k S)
    (only : ∀ i, Closes C.now i t → i = k) (large : 300 < bill C S) (A : Nat → ℝ) :
    Discount C.now k ∧ rho + amount (bill C S) ≤ initial (A k) + reserve C.now A T v := by
  obtain ⟨u,y,z,ku,ut,p,_,pr,_⟩ := dExcess r h.mark h.tr h.pair h.free large
  obtain ⟨o,b⟩ := h.increased only ku p pr
  have pay := o.applied (lt_trans ut lt) (h.pending leg ut) A
  rw [offerValue,if_pos b] at pay
  let R := partners C.now u x y d
  have cost := amount_mono (markedDRefined r h.mark h.tr h.pair h.free p R
    (by intro a ha; exact mem_filter.mpr ⟨mem_univ _,ha⟩))
  rw [amount_add,amount_300] at cost
  change amount (bill C S) ≤ J + bonus R.card at cost
  have full := discountedCover (a := A k) (bonus_range R.card).2
  refine ⟨o.discounted,?_⟩
  exact (show rho + amount (bill C S) ≤ rho + J + bonus R.card by linarith).trans
    (full.trans (add_le_add_right pay _))

#print axioms increases
#print axioms DClose.useReserve
#print axioms DClose.useBonus
end
end Aloha.Time
