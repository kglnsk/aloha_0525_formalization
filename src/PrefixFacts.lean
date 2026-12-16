import FlowTree

/-! Prefix invariance for the observations used by the partner counters. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

theorem symm : Through N H t := fun i l => (h i l).symm

theorem cut (l : i ≤ t) : Through H N i := fun j g => h j (g.trans l)

theorem now : H t = N t := h t le_rfl

theorem pair : Pair H t a b ↔ Pair N t a b := by
  constructor
  · exact fun p => ⟨p.ne, fun z => by rw [← h.now]; exact p.mem z⟩
  · exact fun p => ⟨p.ne, fun z => by rw [h.now]; exact p.mem z⟩

theorem triple : Triple H t a b c ↔ Triple N t a b c := by
  constructor
  · exact fun p => ⟨p.ab,p.ac,p.bc, fun z => by rw [← h.now]; exact p.mem z⟩
  · exact fun p => ⟨p.ab,p.ac,p.bc, fun z => by rw [h.now]; exact p.mem z⟩

theorem single : Single H t a ↔ Single N t a := by rw [Single, Single, h.now]

theorem wasTriple : WasTriple H t ↔ WasTriple N t := by simp only [WasTriple, h.triple]

theorem earlier : Earlier H t a b ↔ Earlier N t a b :=
  exists_congr fun _ => and_congr_right fun l => (h.cut l.le).pair

theorem fresh : Fresh H t a ↔ Fresh N t a :=
  ⟨fun m _ _ l => mt (h.cut l.le).pair.mpr (m l),
   fun m _ _ l => mt (h.cut l.le).pair.mp (m l)⟩

theorem delivered : Delivered H t a ↔ Delivered N t a :=
  exists_congr fun _ => and_congr_right fun l => (h.cut l.le).single

theorem first : First H t a b ↔ First N t a b := and_congr h.pair h.fresh

theorem multiple : Multiple H t a ↔ Multiple N t a := by simp only [Multiple, h.earlier]

theorem newPartner : NewPartner H t a ↔ NewPartner N t a := by
  simp only [NewPartner, Multiple, earlier_step, h.earlier, h.pair]

theorem link : Link H t a b ↔ Link N t a b := by simp only [Link, h.pair, h.newPartner]

theorem matched : MatchAt H t ↔ MatchAt N t := by simp only [MatchAt, h.link]

theorem late (l : i < t) : Late H i t ↔ Late N i t := by
  simp only [Late, (h.cut l.le).link, h.single, h.delivered]

theorem paid : PaidAt H t ↔ PaidAt N t :=
  exists_congr fun _ => and_congr_right fun l => h.late l

theorem partner [Fintype P] : partnerCharge H t = partnerCharge N t := by
  simp only [partnerCharge, token, h.matched, h.paid, h.single, h.newPartner, h.multiple]

end
end Aloha.Time.Through
