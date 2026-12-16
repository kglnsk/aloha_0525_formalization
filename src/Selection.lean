import Interior
import LargeTail

/-! A single Borel choice of all 22 entries, used for both the
matrix and the scalar conditions. Endpoints belong to the left panel. -/
namespace Aloha.Certificate
open TestProof Tests Pricing Aloha.Matrix
open scoped Classical
noncomputable section

def covers (g : Panel) (a : ℝ) : Prop :=
  ell g ≤ a ∧ a ≤ endR g ∧ (ell g = 1/20000 ∨ ell g < a)
def fraction (g : Panel) (a : ℝ) := (a-ell g)/(endR g-ell g)
def scan : List Panel → ℝ → Profile
  | [], _ => Tail.smallRow
  | g::gs, a => if covers g a then prof g (fraction g a) else scan gs a
def witness (a : ℝ) : Profile :=
  if a < 1/20000 then Tail.smallRow else if 7 < a then Tail.bigRow else scan Numeric.gaps a

theorem onPanel {a : ℝ} {g : Panel} (mem : g ∈ Numeric.gaps) (h : covers g a) :
    Pricing.Selected a (prof g (fraction g a)) ∧ Scalar.Tests a (prof g (fraction g a)) := by
  obtain ⟨hl,hr,q⟩ := h
  have pos : 0 < endR g-ell g :=
    sub_pos.mpr (Normal.gapLimits (x:=g.1) (y:=g.2) mem).2
  have t0 : 0 ≤ fraction g a := div_nonneg (sub_nonneg.mpr hl) pos.le
  have t1 : fraction g a ≤ 1 := (div_le_one pos).mpr (by linarith)
  have f : (prof g (fraction g a)).a = a := by
    change lerp (fraction g a) (ell g) (endR g) = a
    unfold lerp fraction
    field_simp
    ring
  have p : Chosen g (fraction g a) := ⟨⟨mem,t0,t1⟩,by rw [f]; exact q⟩
  have e := panel p
  rw [f] at e
  exact ⟨.inr (.inr ⟨g.1.n,g.2.n,_,Normal.gapNodes (x:=g.1) (y:=g.2) mem,t0,t1,rfl,f⟩),e⟩

theorem scan_valid {a : ℝ} {L : List Panel} (s : L ⊆ Numeric.gaps)
    (h : ∃ g ∈ L, covers g a) :
    Pricing.Selected a (scan L a) ∧ Scalar.Tests a (scan L a) := by
  induction L with
  | nil => simp at h
  | cons g gs ih =>
    rw [scan]
    split
    · exact onPanel (s List.mem_cons_self) (by assumption)
    · rename_i hn
      obtain ⟨x,hx,p⟩ := h
      rcases List.mem_cons.mp hx with e|e
      · exact False.elim (hn (e ▸ p))
      exact ih (fun _ q => s (List.mem_cons_of_mem _ q)) ⟨x,e,p⟩

theorem valid (a : ℝ) (ap : 0 < a) :
    Pricing.Selected a (witness a) ∧ Scalar.Tests a (witness a) := by
  rw [witness]
  split
  · rename_i p
    exact ⟨.inl ⟨p,rfl⟩,Tail.small ap p.le⟩
  rename_i l
  split
  · rename_i p
    exact ⟨.inr (.inl ⟨p,rfl⟩),Tail.large p.le⟩
  rename_i r
  obtain ⟨g,t,p,h⟩ := TestProof.choose (le_of_not_gt l) (le_of_not_gt r)
  apply scan_valid (fun _ q => q)
  exact ⟨g,p.mem,h ▸ p.la,h ▸ p.ar,h ▸ p.first_or_inner⟩

theorem measurable_covers (g : Panel) : MeasurableSet {a | covers g a} := by
  have c : MeasurableSet { _x : ℝ | ell g = 1/20000} := by
    by_cases h : ell g = 1/20000 <;> simp [h]
  exact (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_le measurable_id measurable_const).inter
      (c.union (measurableSet_lt measurable_const measurable_id)))

def LinearEntry (f : Profile → ℝ) :=
  ∀ x y t, f (Pricing.segment x y t) = lerp t (f x) (f y)

theorem measurable_scan {f : Profile → ℝ} (h : LinearEntry f) (L : List Panel) :
    Measurable (fun a => f (scan L a)) := by
  induction L with
  | nil => simp only [scan]; exact measurable_const
  | cons g gs ih =>
    simp only [scan,apply_ite f]
    apply Measurable.ite (measurable_covers g) _ ih
    simp only [prof, Normal.point,h _ _ _,lerp,fraction]
    fun_prop

theorem measurable_entry {f : Profile → ℝ} (h : LinearEntry f) :
    Measurable (fun a => f (witness a)) := by
  simp only [witness,apply_ite f]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (measurable_scan h _))

#print axioms valid
#print axioms measurable_entry
end
end Aloha.Certificate
