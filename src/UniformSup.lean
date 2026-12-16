import UniformLabels

/-! The supremum ranges over all finite labellings, including any
choice of finite label type. No default zero is inserted, since
some of the required charges are strictly negative. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (D t) (wn : 0 ≤ w)

def labelSet (n : Profile) (x : Multiset K) : Set ℝ :=
  {c | ∃ (P : Type) (fin : Fintype P) (loc : P → K),
    cloud (@univ P fin) loc = x ∧ c = @Frame.labelCost P K _ fin t (D.frame t wn n loc)}

def labelSup (n : Profile) (x : Multiset K) := sSup (D.labelSet t wn n x)

theorem labelSet_nonempty (n : Profile) (x : Multiset K) : (D.labelSet t wn n x).Nonempty := by
  obtain ⟨m,loc,e⟩ := cloud_exists x
  exact ⟨_,Fin m,inferInstance,loc,e,rfl⟩

variable {D t wn}

theorem labelSet_bound {c : ℝ} (m : c ∈ D.labelSet t wn n x) :
    |c| ≤ Frame.labelBound n t := by
  obtain ⟨P,fin,loc,_,rfl⟩ := m
  let : Fintype P := fin
  exact Frame.label_range _

theorem label_le {P : Type} [Fintype P] (A : Frame P K t) :
    A.labelCost ≤ A.tape.labelSup t A.wn A.n A.z :=
  le_csSup ⟨Frame.labelBound A.n t,fun _ h => (abs_le.mp (labelSet_bound h)).2⟩
    ⟨P,inferInstance,A.loc,rfl,rfl⟩

theorem labelSup_le {r : ℝ} (m : ∀ (P : Type) [Fintype P] (loc : P → K),
    cloud univ loc = x → (D.frame t wn n loc).labelCost ≤ r) :
    D.labelSup t wn n x ≤ r := by
  apply csSup_le (D.labelSet_nonempty t wn n x)
  rintro c ⟨P,fin,loc,e,rfl⟩
  exact @m P fin loc e

theorem labelSup_bdd (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (n : Profile) :
    Bdd (D.labelSup t wn n) := by
  refine ⟨_,Frame.labelBound_nn n t,fun x => abs_le.mpr ⟨?_,?_⟩⟩
  · obtain ⟨m,loc,rfl⟩ := cloud_exists x
    exact (abs_le.mp (Frame.label_range (D.frame t wn n loc))).1.trans (label_le _)
  exact labelSup_le (fun _ _ _ _ => (abs_le.mp (Frame.label_range _)).2)

#print axioms label_le
#print axioms labelSup_le
#print axioms labelSup_bdd

end
end Aloha.Tape
