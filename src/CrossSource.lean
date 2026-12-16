import CrossPrice

/-! Charge nonadjacent pairs to actual ordered occurrences of the
two deleted packets. Source injectivity rules out multiplicity. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

theorem sum_injective {S T : Type} {s : Finset S} {u : Finset T}
    (j : S → T) (inj : Function.Injective j) (sub : ∀ i ∈ s, j i ∈ u)
    {f : S → ℝ} {g : T → ℝ} (nn : ∀ b, 0 ≤ g b) (le : ∀ i ∈ s, f i ≤ g (j i)) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ u, g a := by
  have b : s.image j ⊆ u := by
    intro a h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact sub i m
  have h := sum_le_sum_of_subset_of_nonneg (f:=g) b (fun a _ _ => nn a)
  rw [sum_image inj.injOn] at h
  exact (sum_le_sum le).trans h

theorem crossing_le (v : A.Valid) (s : lives A.w A.z) :
    A.crossing ≤ pairs (A.tape.crossSource t A.w A.n) A.z := by
  rw [crossing,Graph.cross,z,pair_cloud]
  simp only [sum_div,← sum_filter]
  refine sum_injective A.src (source_inj v) (fun _ _ => mem_univ _)
    (fun _ => sum_nonneg fun _ _ => Tape.crossSource_nn _ A.wn _ _ _ _ _) ?_
  intro q _
  refine sum_injective A.src (source_inj v) ?_
    (fun _ => Tape.crossSource_nn _ A.wn _ _ _ _ _) ?_
  · intro r h
    have e : A.apart q r := (mem_filter.mp h).2
    exact mem_erase.mpr ⟨(e.separate v).1.symm,mem_univ _⟩
  intro r h
  have e : A.apart q r := (mem_filter.mp h).2
  exact e.charge v s

#print axioms crossing_le
end
end Aloha.Frame
