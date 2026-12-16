import Std
/-!
Primary reassignment for fixed outside labels x,y.
A slot is relevant (base) when deleting the origin p,z leaves exactly x,y.
P, Z, D tell whether that slot's query contains p, z, or the new position d.
Only old slots count: base is false past the chosen finite horizon.
-/
namespace Aloha.Exchange
abbrev Profile := Nat → Prop

def Witness (base P Z : Profile) (h : Nat) := base h ∧ P h ∧ ¬ Z h
def LastWitness (base P Z : Profile) (h : Nat) :=
  Witness base P Z h ∧ ∀ i, h < i → ¬ Witness base P Z i

/-- After replacement two positions remain: the retained one and d. -/
def PairAt (base retained D : Profile) (i : Nat) := base i ∧ ¬retained i ∧ ¬D i
def TripleAt (base retained D : Profile) (i : Nat) :=
  base i ∧ ((retained i ∧ ¬D i) ∨ (¬retained i ∧ D i))
def Closed (base retained D : Profile) (k : Nat) :=
  ∃ i, i < k ∧ PairAt base retained D i

/-- Keep z when replacing p; keep p when replacing z. -/
def Rule (base P Z D : Profile) (h k : Nat) (retained : Profile) :=
  (D h ∧ k = h ∧ retained = Z) ∨
  (¬D h ∧ k = h ∧ retained = P ∧ ∀ i, h < i → ¬PairAt base P D i) ∨
  (¬D h ∧ h < k ∧ retained = Z ∧ PairAt base P D k ∧
    ∀ i, k < i → ¬ PairAt base P D i)

theorem lastOfBounded (F : Profile) (n : Nat) (ex : ∃ i, i ≤ n ∧ F i) :
    ∃ k, k ≤ n ∧ F k ∧ ∀ i, i ≤ n → k < i → ¬F i := by
  induction n with
  | zero => exact ⟨0,by omega,by obtain ⟨i,hi,fi⟩ := ex; grind,
                   by intro i hi h; omega⟩
  | succ n ih =>
    by_cases h : F (n+1)
    · exact ⟨n+1,by omega,h,by intro i hi lt; omega⟩
    · obtain ⟨i,hi,fi⟩ := ex
      have ni : i ≤ n := by grind
      obtain ⟨k,hk,fk,lk⟩ := ih ⟨i,ni,fi⟩
      refine ⟨k,by omega,fk,?_⟩
      intro j hj lt
      by_cases e : j = n+1
      · exact e.symm ▸ h
      · exact lk j (by omega) lt

variable {base P Z D R : Profile} {h k : Nat}

theorem assign (bound : ∃ n, ∀ i, base i → i ≤ n)
    (P Z D : Profile) (h : Nat) : ∃ k R, Rule base P Z D h k R := by
  by_cases dh : D h
  · exact ⟨h,Z,Or.inl ⟨dh,rfl,rfl⟩⟩
  by_cases later : ∃ i, h < i ∧ PairAt base P D i
  · obtain ⟨n,lim⟩ := bound
    obtain ⟨i,lt,t⟩ := later
    obtain ⟨k,_,⟨hk,atK⟩,last⟩ :=
      lastOfBounded (fun j => h < j ∧ PairAt base P D j) n ⟨i,lim i t.1,lt,t⟩
    exact ⟨k,Z,Or.inr (Or.inr ⟨dh,hk,rfl,atK,fun j kj hj =>
      last j (lim j hj.1) kj ⟨Nat.lt_trans hk kj,hj⟩⟩)⟩
  · exact ⟨h,P,Or.inr (Or.inl ⟨dh,rfl,rfl,fun j hj t => later ⟨j,hj,t⟩⟩)⟩

/-- The selected slot is a triple, there is no later pair x,y, and a switch
uses a z,x,y triple which was closed at birth in the changed trajectory. -/
theorem primary (openXY : ∀ i, base i → P i ∨ Z i)
    (last : LastWitness base P Z h) (step : Rule base P Z D h k R) :
    TripleAt base R D k ∧ (∀ i, k < i → ¬ PairAt base R D i) ∧
    (k ≠ h → Witness base Z P k ∧ Closed base R D k) := by
  obtain ⟨⟨bh,ph,zh⟩,latest⟩ := last
  have safe : ∀ i, h < i → ¬ PairAt base Z D i := by
    rintro i lt ⟨bi,zi,_⟩
    exact latest i lt ⟨bi,(openXY i bi).resolve_right zi,zi⟩
  rcases step with ⟨dh,rfl,rfl⟩ | ⟨dh,rfl,rfl,l⟩ | ⟨dh,hk,rfl,⟨bk,pk,dk⟩,_⟩
  · exact ⟨⟨bh,Or.inr ⟨zh,dh⟩⟩,safe,fun no => False.elim (no rfl)⟩
  · exact ⟨⟨bh,Or.inl ⟨ph,dh⟩⟩,l,fun no => False.elim (no rfl)⟩
  · have zk := (openXY k bk).resolve_left pk
    exact ⟨⟨bk,Or.inl ⟨zk,dk⟩⟩,fun i ki => safe i (Nat.lt_trans hk ki),
      fun _ => ⟨⟨bk,zk,pk⟩,h,hk,bh,zh,dh⟩⟩

/-- The last witness and the destination are unique for a fixed direction. -/
theorem uniqueDirection {h' k' : Nat} {R' : Profile}
    (l : LastWitness base P Z h) (l' : LastWitness base P Z h')
    (s : Rule base P Z D h k R) (s' : Rule base P Z D h' k' R') :
    h = h' ∧ k = k' ∧ R = R' := by
  have eq : h = h' := by
    rcases Nat.lt_trichotomy h h' with lt | eq | gt
    · exact False.elim (l.2 h' lt l'.1)
    · exact eq
    · exact False.elim (l'.2 h gt l.1)
  subst h'
  unfold Rule at s s'
  grind

/-- Two opposite directions arriving at one slot force a switch and
an earlier internal pair. Thus this cannot happen on an open triple. -/
theorem doubleUse {h' : Nat}
    (openXY : ∀ i, base i → P i ∨ Z i)
    (l : LastWitness base P Z h) (l' : LastWitness base Z P h')
    (s : Rule base P Z D h k R) (s' : Rule base Z P D h' k R) :
    (k ≠ h ∨ k ≠ h') ∧ Closed base R D k := by
  by_cases diff : k = h
  · have one : k ≠ h' := by
      intro eq
      have ph := l.1.2.1
      have np := l'.1.2.2
      grind
    exact ⟨Or.inr one,((primary (fun i a => (openXY i a).symm) l' s').2.2 one).2⟩
  · exact ⟨Or.inl diff,((primary openXY l s).2.2 diff).2⟩

#print axioms assign
#print axioms primary
#print axioms uniqueDirection
#print axioms doubleUse
end Aloha.Exchange
