import PrefixPayout

/-! Charges for the first two deliveries depend only on the prefix
ending at the delivery, even when the third member is still pending. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

theorem delivery_fwd (p : Delivery H k t d) : Delivery N k t d := by
  have a := h k p.old.le
  refine ⟨p.old,a ▸ p.member,h.single.mp p.single,h.fresh.mp p.fresh,?_,?_,?_⟩
  · simpa only [← a,← h.fresh] using p.paired
  · intro x l
    exact mt h.delivered.mpr (p.pending x (a.symm ▸ l))
  exact fun _ l => mt (h.internal p.old.le l.le).mpr (p.intact l)

theorem delivery : Delivery H k t d ↔ Delivery N k t d :=
  ⟨h.delivery_fwd,h.symm.delivery_fwd⟩

theorem second_fwd (p : Second H k i t a b) : Second N k i t a b := by
  have l := (p.old.trans p.earlier).le
  have a' := h k l
  exact ⟨(h.cut l).wasTriple.mp p.tr,a' ▸ p.one,a' ▸ p.two,p.ne,p.old,p.earlier,
    (h.cut p.earlier.le).single.mp p.first,h.single.mp p.second,
    fun x r => h.fresh.mp (p.fresh x (a'.symm ▸ r))⟩

theorem second : Second H k i t a b ↔ Second N k i t a b :=
  ⟨h.second_fwd,h.symm.second_fwd⟩

theorem lastOut (l : k ≤ t) : LastOut H k t a b c ↔ LastOut N k t a b c := by
  constructor
  · rintro ⟨u,⟨i,p⟩,s⟩
    exact ⟨(h.cut l).triple.mp u,⟨i,h.second.mp p⟩,mt h.delivered.mpr s⟩
  rintro ⟨u,⟨i,p⟩,s⟩
  exact ⟨(h.cut l).triple.mpr u,⟨i,h.second.mpr p⟩,mt h.delivered.mp s⟩

theorem firstDue (l : k ≤ t) : FirstDue H k t ↔ FirstDue N k t := by
  simp only [FirstDue,(h.cut l).wasTriple,h.delivery]

theorem secondDue (l : k ≤ t) : SecondDue H k t ↔ SecondDue N k t := by
  simp only [SecondDue,h.lastOut l]

theorem firstCost_eq : firstCost H t = firstCost N t := by
  unfold firstCost due
  refine sum_congr rfl fun k l => ?_
  simp only [h.firstDue (mem_range.mp l).le]

theorem secondCost_eq : secondCost H t = secondCost N t := by
  unfold secondCost due
  refine sum_congr rfl fun k l => ?_
  simp only [h.secondDue (mem_range.mp l).le]

end
end Aloha.Time.Through
