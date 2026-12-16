import Std
/-!
Support of the conditional integral for an ordered pair.
Index j enumerates *collision* slots. Candidate locations already lie in U.
n j counts all other original participants, including later deliveries.
A Bool profile records membership of one position in each old query.
-/
namespace Aloha.Rectangle

abbrev Profile := Nat → Bool
def count (m : Nat) (x z : Bool) := m + x.toNat + z.toNat

/-- At each old collision check the original response, freeness of x
before the origin, the specified pair at birth, and no new partner later. -/
def Local (i j m : Nat) (x z : Bool) : Prop :=
  2 ≤ count m x z ∧
  (j < i → x = true → count m x z ≠ 2) ∧
  (j = i → m = 0 ∧ x = true ∧ z = true) ∧
  (i < j → count m x z = 2 → x = z)

def Active (i last : Nat) (n : Nat → Nat) (X Z : Profile) :=
  i ≤ last ∧ ∀ j, j ≤ last → Local i j (n j) (X j) (Z j)

/-- Origin i must be the first slot emptied by joint deletion. -/
def Origin (i last : Nat) (n : Nat → Nat) :=
  i ≤ last ∧ n i = 0 ∧ ∀ j, j < i → n j ≠ 0

def InR (i last : Nat) (n : Nat → Nat) (X : Profile) :=
  ∀ j, j ≤ last → (n j = 0 ∨ (i < j ∧ n j = 1)) → X j = true

def InS (last : Nat) (n : Nat → Nat) (Z : Profile) :=
  ∀ j, j ≤ last → n j ≤ 1 → Z j = true

theorem local_iff (i j m : Nat) (x z : Bool) :
    Local i j m x z ↔
    (j = i → m = 0) ∧ (j < i → m ≠ 0) ∧
    ((m = 0 ∨ (i < j ∧ m = 1)) → x = true) ∧
    (m ≤ 1 → z = true) := by
  cases x <;> cases z <;> simp [Local,count] <;> omega

/-- Exact factorization for histories of arbitrary finite length. -/
theorem rectangle (i last : Nat) (n : Nat → Nat) (X Z : Profile) :
    Active i last n X Z ↔
      Origin i last n ∧ InR i last n X ∧ InS last n Z := by
  constructor
  · rintro ⟨hl,old⟩
    have facts := fun j hj => (local_iff ..).mp (old j hj)
    exact ⟨⟨hl,(facts i hl).1 rfl,fun j l => (facts j (by omega)).2.1 l⟩,
      fun j hj => (facts j hj).2.2.1,fun j hj => (facts j hj).2.2.2⟩
  · rintro ⟨⟨hl,hi,hb⟩,xr,zs⟩
    refine ⟨hl,fun j hj => (local_iff ..).mpr ?_⟩
    exact ⟨fun e => e.symm ▸ hi, hb j, xr j hj, zs j hj⟩

theorem reverseOrder {i last : Nat} {n : Nat → Nat} {X Z : Profile}
    (h : Active i last n X Z) :
    Active i last n Z X ↔ InS last n X := by
  obtain ⟨birth,_,zs⟩ := (rectangle ..).mp h
  rw [rectangle]
  exact ⟨fun h => h.2.2,fun xs =>
     ⟨birth,fun j hj needed => zs j hj (by omega),xs⟩⟩

#print axioms rectangle
#print axioms reverseOrder
end Aloha.Rectangle
