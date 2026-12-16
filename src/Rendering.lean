import FinitePolicy

/-! Any family of measurable ternary queries is represented exactly by
finite masks at a fixed horizon. No point of a positive-measure
cell is distinguished, even after conditioning on a public word. -/
namespace Aloha.Reference.Policy
open MeasureTheory Finset Poisson Real
open scoped Classical
noncomputable section

variable {X K : Type} [MeasurableSpace X] (plan : Policy X) (μ : Measure X)
    [IsFiniteMeasure μ]

theorem num_eq (P : Poisson.Partition X K) (S : Finset K) (x : Multiset X) :
    num (P.region S) x = Poisson.count S (x.map P.tag) := by
  rw [num,Poisson.count,Multiset.filter_map,Multiset.card_map]
  exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ => Iff.rfl))

theorem render [Fintype K] (P : Poisson.Partition X K) (Q : History → Finset K)
    (n : ℕ) (A : Finset K) (h : History) (q : ∀ s ∈ words h n, P.region (Q s) = plan.query s)
    (x : Multiset X) (c d : ℝ) :
    plan.run μ x c d n (P.region A) h =
    (Program.build (P.w μ) Q false n A h).evalPath c d (x.map P.tag) := by
  induction n generalizing A h with
  | zero =>
    rw [run,Program.build,P.length μ]
    split <;> rfl
  | succ n ih =>
    have e : P.region (A ∩ Q h) = P.region A ∩ plan.query h := by
      rw [← q h (by simp [words])]
      ext k
      simp [Poisson.Partition.region]
    have t : P.region A \ P.region (A ∩ Q h) = P.region (A \ (A ∩ Q h)) := by
      ext k
      simp [Poisson.Partition.region]
      exact fun a => Or.inl a
    have sub (j : Reply) : ∀ s ∈ words (j::h) n, P.region (Q s) = plan.query s := by
      intro s hs
      apply q
      cases j <;> simp [words,hs]
    rw [run,Program.build,P.length μ]
    split
    · rfl
    simp only [← e,t,Tree.evalPath,Bool.false_eq_true,false_and,if_false,num_eq,
      ih _ _ (sub .idle),ih _ _ (sub .success),ih _ _ (sub .collision)]

abbrev tags (n : ℕ) := (words [] n → Bool)
def W (n : ℕ) := (plan.mask (words [] n)).w μ
def program (n : ℕ) (trim : Bool) (k : ℕ) :=
  Program.build (plan.W μ n) (bit (words [] n)) trim k univ []

theorem nested {k n : ℕ} (p : k ≤ n) (h : History) :
    words h k ⊆ words h n := by
  induction k generalizing n h with
  | zero => simp [words]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have d := Nat.le_of_succ_le_succ p
      rw [words,words]
      exact insert_subset_insert h (union_subset_union
        (union_subset_union (ih d _) (ih d _)) (ih d _))

theorem common {k n : ℕ} (p : k ≤ n) (x : Multiset X) (c d : ℝ) :
    plan.run μ x c d k Set.univ [] =
    (plan.program μ n false k).evalPath c d (x.map (plan.mask (words [] n)).tag) := by
  have t := plan.render μ (plan.mask (words [] n)) (bit (words [] n)) k univ []
    (fun _ hs => plan.mask_eq (nested p [] hs)) x c d
  rw [show (plan.mask (words [] n)).region univ = Set.univ by
    ext; simp [Poisson.Partition.region]] at t
  exact t

variable [Schedule]

def horizon (n : ℕ) : Frontier (μ.real Set.univ) actualWeights where
  Atom := tags n
  finite := inferInstance
  w := plan.W μ n
  wn := Poisson.Partition.nn _ _
  size_eq := Poisson.Partition.mass _ _
  tree := plan.program μ n true n
  legal := Program.legal _ _ (Poisson.Partition.nn _ _) _ _ _ (Word.initial_rem _)

theorem depth (n : ℕ) : (plan.horizon μ n).tree.atMost n :=
  Program.depth (plan.W μ n) (bit (words [] n)) true n univ []

omit [Schedule] in
theorem at_mean (n : ℕ) (c d : ℝ) :
    Poisson.expect μ (fun x => plan.run μ x c d n Set.univ []) =
    exp (-size (plan.W μ n))*U (plan.W μ n) ((plan.program μ n true n).evalPath c d) := by
  simp_rw [plan.common μ (le_refl n)]
  rw [Poisson.Partition.expectation]
  exact congrArg (fun v => exp (-size (plan.W μ n))*v)
    (U_congr (Poisson.Partition.nn _ _) fun _ h => (Program.trimmed _ _
      (Poisson.Partition.nn _ _) _ _ _ h c d).symm)

#print axioms render
#print axioms at_mean
end
end Aloha.Reference.Policy
