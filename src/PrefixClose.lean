import PrefixFacts

/-! A closure, including priority among simultaneous closures, can be
decided from the labelled incidences through the closing slot. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

theorem internal (l : k ≤ t) (m : i ≤ t) : Internal H k i ↔ Internal N k i := by
  simp only [Internal, h k l, (h.cut m).pair]

theorem closed : Closed H t ↔ Closed N t :=
  exists_congr fun _ => and_congr_right fun l => h.internal le_rfl l.le

theorem discount : Discount H t ↔ Discount N t := by simp only [Discount,h.now,h.fresh]

theorem anyFresh : AnyFresh H t ↔ AnyFresh N t := by simp only [AnyFresh,h.now,h.fresh]

theorem provision_eq (a : L t = R t) : provision H L t = provision N R t := by
  simp only [provision, allocation, h.wasTriple, h.closed, h.discount, h.anyFresh, a]

theorem closes_fwd (p : Closes H k t) : Closes N k t :=
  ⟨(h.cut p.lt.le).wasTriple.mp p.tr,p.lt,
   (h.internal p.lt.le le_rfl).mp p.now,
   fun _ l => mt (h.internal p.lt.le l.le).mpr (p.first l)⟩

theorem closes : Closes H k t ↔ Closes N k t := ⟨h.closes_fwd,h.symm.closes_fwd⟩

theorem cuts : Cuts H t a b ↔ Cuts N t a b := by simp only [Cuts,h.now]

theorem live_fwd (p : Live H t i a b) : Live N t i a b :=
  ⟨p.lt,(h.cut p.lt.le).first.mp p.start,
   fun _ l r => mt (h.cut r.le).cuts.mpr (p.kept l r)⟩

theorem live : Live H t i a b ↔ Live N t i a b := ⟨h.live_fwd,h.symm.live_fwd⟩

theorem reversible_fwd (p : Reversible H t a) : Reversible N t a := by
  obtain ⟨i,b,w,f⟩ := p
  exact ⟨i,b,h.live.mp w,(h.cut w.lt.le).fresh.mp f⟩

theorem reversible : Reversible H t a ↔ Reversible N t a :=
  ⟨h.reversible_fwd,h.symm.reversible_fwd⟩

theorem joins_fwd (p : Joins H t a b) : Joins N t a b := by
  obtain ⟨i,j,x,y,r,s,f,g,l,m⟩ := p
  exact ⟨i,j,x,y,h.live.mp r,h.live.mp s,(h.cut r.lt.le).fresh.mp f,
    (h.cut s.lt.le).fresh.mp g,l,m⟩

theorem joins : Joins H t a b ↔ Joins N t a b := ⟨h.joins_fwd,h.symm.joins_fwd⟩

theorem uu : UU H t ↔ UU N t := by simp only [UU,h.pair,h.fresh]

theorem dd : DD H t ↔ DD N t := by simp only [DD,h.pair,h.reversible,h.fresh]

theorem mixed : Mixed H t ↔ Mixed N t := by simp only [Mixed,h.pair,h.fresh]

theorem joining : Joining H t ↔ Joining N t := by simp only [Joining,h.pair,h.joins]

theorem earliest : Earliest H k t ↔ Earliest N k t := by simp only [Earliest,h.closes]

theorem mark : Mark H k t ↔ Mark N k t := by simp only [Mark,h.closes,h.uu,h.dd]

end
end Aloha.Time.Through
