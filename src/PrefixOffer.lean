import PrefixDelivery

/-! The maximum is over past proposals only. Both the admissibility
of a proposal and its value can be read from its own prefix. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

theorem offer_fwd (p : Offer H k t x y v d) : Offer N k t x y v d := by
  have g := h.cut p.lt.le
  refine ⟨g.triple.mp p.tr,p.lt,
    fun _ l => mt (h.internal p.lt.le l.le).mpr (p.openSoFar l),
    h.first.mp p.first,g.discount.mp p.discounted,h.fresh.mp p.owner,
    ?_,?_,?_⟩
  · rw [← h.now]; exact p.outV
  · rw [← h.now]; exact p.outD
  simpa only [h.earlier,h.now] using p.partner

theorem offer : Offer H k t x y v d ↔ Offer N k t x y v d :=
  ⟨h.offer_fwd,h.symm.offer_fwd⟩

theorem boost : Boost H k t x y v ↔ Boost N k t x y v := by
  constructor
  · exact fun p => ⟨h.fresh.mp p.1,fun _ _ l m g => p.2 l m ((h.cut l.le).triple.mpr g)⟩
  exact fun p => ⟨h.fresh.mpr p.1,fun _ _ l m g => p.2 l m ((h.cut l.le).triple.mp g)⟩

theorem prior : Prior H t x y d a ↔ Prior N t x y d a :=
  and_congr h.earlier (exists_congr fun _ =>
    and_congr_right fun l => (h.cut l.le).triple)

variable [Fintype P]

theorem partners_eq : partners H t x y d = partners N t x y d := by simp only [partners,h.prior]

theorem offerValue_eq (e : L k = R k) :
    offerValue H L k t x y v d = offerValue N R k t x y v d := by
  simp only [offerValue,h.boost,h.partners_eq,e]

variable (e : ∀ i, i ≤ t → L i = R i)
include e

theorem offers_sub (l : u ≤ t+1) : offers H L u v ⊆ offers N R u v := by
  rintro b (z|⟨k,i,x,y,d,r,p,f,g⟩)
  · exact Or.inl z
  have m : i ≤ t := Nat.le_of_lt_succ (r.trans_le l)
  have a := h.cut m
  exact Or.inr ⟨k,i,x,y,d,r,a.offer.mp p,mt a.delivered.mpr f,
    g.trans (a.offerValue_eq (e k (p.lt.le.trans m)))⟩

theorem reserve_eq (l : u ≤ t+1) : reserve H L u v = reserve N R u v :=
  congrArg sSup (Set.Subset.antisymm (h.offers_sub e l)
    (h.symm.offers_sub (fun i r => (e i r).symm) l))

theorem increase_eq : increase H L t v = increase N R t v :=
  congrArg₂ (· - ·) (h.reserve_eq e le_rfl) (h.reserve_eq e (Nat.le_succ t))

end
end Aloha.Time.Through
