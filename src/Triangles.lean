import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! The three private groups, their three missed pairs and the number
of deletions of a four-point configuration giving such a triangle. -/
namespace Aloha.Groups
open Classical Finset
noncomputable section
variable {G P : Type}

abbrev Edge (G : Type) := Finset G
abbrev Face (G : Type) := Finset (Edge G)

def Triangle (F : Face G) :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {{a,b},{a,c},{b,c}}

def Meet (e f : Edge G) := ∃ a, a ∈ e ∧ a ∈ f

variable {F T : Face G} {e f g : Edge G} {a b c : G}

theorem three_ne (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a,b} : Edge G) ≠ {a,c} ∧ ({a,b} : Edge G) ≠ {b,c} ∧ ({a,c} : Edge G) ≠ {b,c} := by
  have nb : b ∉ ({a,c} : Edge G) := by simp [ab.symm,bc]
  have na : a ∉ ({b,c} : Edge G) := by simp [ab,ac]
  have ha : a ∈ ({a,b} : Edge G) := by simp
  have ha' : a ∈ ({a,c} : Edge G) := by simp
  have hb : b ∈ ({a,b} : Edge G) := by simp
  grind

theorem Triangle.size (h : Triangle F) : F.card = 3 := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := h
  obtain ⟨x,y,z⟩ := three_ne u v w
  exact card_eq_three.mpr ⟨_,_,_,x,y,z,rfl⟩

theorem Triangle.edge (h : Triangle F) (m : e ∈ F) : e.card = 2 := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := h
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact card_eq_two.mpr ⟨_,_,u,rfl⟩
  · exact card_eq_two.mpr ⟨_,_,v,rfl⟩
  · exact card_eq_two.mpr ⟨_,_,w,rfl⟩

theorem Triangle.meet (h : Triangle F) (m : e ∈ F) (n : f ∈ F) : Meet e f := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := h
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
    first | (refine ⟨a,?_,?_⟩ <;> simp <;> done) | (refine ⟨b,?_,?_⟩ <;> simp <;> done) | (refine ⟨c,?_,?_⟩ <;> simp)

theorem edgeEq (hc : e.card = 2) (ha : a ∈ e) (hb : b ∈ e) (ab : a ≠ b) : e = {a,b} := by
  have s : ({a,b} : Edge G) ⊆ e := by intro v hv; simp only [mem_insert,mem_singleton] at hv; grind
  exact (eq_of_subset_of_card_le s (by rw [hc,card_eq_two.mpr ⟨a,b,ab,rfl⟩])).symm

theorem Triangle.maximal (h : Triangle F) (hc : e.card = 2)
    (all : ∀ f ∈ F, Meet e f) : e ∈ F := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := h
  have good : ∀ x y, ({x,y} : Edge G) ∈ ({{a,b},{a,c},{b,c}} : Face G) →
      x ∈ e ∨ y ∈ e := by
    intro x y g
    obtain ⟨z,hz,n⟩ := all _ g
    simp only [mem_insert,mem_singleton] at n
    grind
  have := good a b (by simp)
  have := good a c (by simp)
  have := good b c (by simp)
  simp only [mem_insert,mem_singleton]
  by_cases ea : a ∈ e
  · by_cases eb : b ∈ e
    · exact .inl (edgeEq hc ea eb u)
    · exact .inr (.inl (edgeEq hc ea (by grind) v))
  · exact .inr (.inr (edgeEq hc (by grind) (by grind) w))

theorem Triangle.complete (h : Triangle F) (l : Triangle T)
    (all : ∀ e ∈ F, ∀ f ∈ T, Meet e f) : F = T := by
  exact eq_of_subset_of_card_le
    (fun e he => l.maximal (h.edge he) (all e he)) (by rw [h.size,l.size])

/-- For two fixed distinct edges, the third is their symmetric difference. -/
theorem Triangle.parity (h : Triangle F) (m : e ∈ F) (n : f ∈ F) (o : g ∈ F)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) (v : G) :
    v ∈ g ↔ (v ∈ e ↔ v ∉ f) := by
  obtain ⟨a,b,c,u,w,z,rfl⟩ := h
  simp only [mem_insert,mem_singleton] at m n o
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;> rcases o with rfl|rfl|rfl <;>
    first | exact False.elim (ef rfl) | exact False.elim (eg rfl) |
      exact False.elim (fg rfl) | (simp only [mem_insert,mem_singleton]; grind)

theorem Triangle.third (h : Triangle F) (l : Triangle T)
    (m : e ∈ F) (n : f ∈ F) (o : g ∈ F) {d : Edge G}
    (m' : e ∈ T) (n' : f ∈ T) (o' : d ∈ T)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) (ed : e ≠ d) (fd : f ≠ d) :
    g = d := by
  ext v
  exact (h.parity m n o ef eg fg v).trans (l.parity m' n' o' ef ed fd v).symm

/-- Each private group is missed by the two other points. Distinctness
of two groups follows from the set differences for the complementary
background. These conditions suffice even with additional groups. -/
theorem privateGroups (e f g : Edge G) (he : e.card = 2) (hf : f.card = 2)
    (hg : g.card = 2) (a b c : G) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eb : b ∈ e) (ec : c ∈ e) (fa : a ∈ f) (fc : c ∈ f) (ga : a ∈ g) (gb : b ∈ g) :
    Triangle {e,f,g} := by
  refine ⟨a,b,c,ab,ac,bc,?_⟩
  rw [edgeEq he eb ec bc,edgeEq hf fa fc ac,edgeEq hg ga gb ab]
  ext w
  simp only [mem_insert,mem_singleton]
  grind

variable {S : Finset P} {x y z : P}

def Gives (S : Finset P) (miss : P → Edge G) (x : P) :=
  x ∈ S ∧ Triangle ((S.erase x).image miss)

theorem Gives.injective {miss : P → Edge G} (h : Gives S miss x) (four : S.card = 4) :
    Set.InjOn miss (↑(S.erase x) : Set P) := by
  apply card_image_iff.mp
  rw [h.2.size,card_erase_of_mem h.1,four]

theorem Gives.copy {miss : P → Edge G} (h : Gives S miss x) (j : Gives S miss y)
    (four : S.card = 4) (ne : x ≠ y) : miss x = miss y := by
  have ha : ((S.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,j.1⟩),card_erase_of_mem h.1,four]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp ha
  have ma : a ∈ (S.erase x).erase y := by rw [eq]; simp
  have mb : b ∈ (S.erase x).erase y := by rw [eq]; simp
  simp only [mem_erase] at ma mb
  have ax : a ∈ S.erase x := mem_erase.mpr ma.2
  have bx : b ∈ S.erase x := mem_erase.mpr mb.2
  have ay : a ∈ S.erase y := mem_erase.mpr ⟨ma.1,ma.2.2⟩
  have by' : b ∈ S.erase y := mem_erase.mpr ⟨mb.1,mb.2.2⟩
  have xy : x ∈ S.erase y := mem_erase.mpr ⟨ne,h.1⟩
  have yx : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,j.1⟩
  exact j.2.third h.2 (mem_image_of_mem miss ay) (mem_image_of_mem miss by')
    (mem_image_of_mem miss xy) (mem_image_of_mem miss ax) (mem_image_of_mem miss bx)
    (mem_image_of_mem miss yx) (fun e => ab (j.injective four ay by' e))
    (fun e => ma.2.1 (j.injective four ay xy e)) (fun e => mb.2.1 (j.injective four by' xy e))
    (fun e => ma.1 (h.injective four ax yx e)) (fun e => mb.1 (h.injective four bx yx e))

theorem atMostTwoDeletions (S : Finset P) (four : S.card = 4) (miss : P → Edge G) :
    (S.filter (Gives S miss)).card ≤ 2 := by
  let D := S.filter (Gives S miss)
  by_cases h : D.card ≤ 1
  · exact h.trans (by decide)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < D.card)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (by omega : 1 < D.card) x
  have gx := (mem_filter.mp hx).2
  have gy := (mem_filter.mp hy).2
  have eq := gy.copy gx four ne
  have sub : D ⊆ {x,y} := by
    intro z hz
    by_cases zx : z = x
    · simp [zx]
    by_cases zy : z = y
    · simp [zy]
    have gz := (mem_filter.mp hz).2
    exact False.elim (ne (gz.injective four (mem_erase.mpr ⟨Ne.symm zy,gy.1⟩)
      (mem_erase.mpr ⟨Ne.symm zx,gx.1⟩) eq))
  exact (card_le_card sub).trans card_le_two

#print axioms privateGroups
#print axioms atMostTwoDeletions
end
end Aloha.Groups
