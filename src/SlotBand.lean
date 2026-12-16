import InsertCount

/-! The three exterior types and the restricted first-coordinate set,
expressed by counts in the original multiset, including past deliveries. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Reference.Word
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] (D : Tape K) (t i : ℕ)

def band (x : Multiset K) : Band (D.rect t i x) (D.ask t) :=
  (D.prior t x).band (D.ask t) (D.restOf t x) i

def category (l : K) (x : Multiset K) :=
  (D.prior t x).classify (D.ask t) (D.restOf t x) l

def short (l : K) (x : Multiset K) (j : ℕ) :=
  D.Seen t j ∧ 2 ≤ Poisson.count (D.ask j) x ∧
    Poisson.count (D.ask j \ D.ask t) x + (if l ∈ D.ask j then 1 else 0) < 2

def available (v : K) (x : Multiset K) := v ∈ x ∧ D.pending t v ∧ v ∉ D.ask t

def tight (k : K) (x : Multiset K) :=
  ∀ j, D.Seen t j → Poisson.count (D.ask j) x = 1 →
    Poisson.count (D.ask j \ D.ask t) x = 0 → k ∈ D.ask j

theorem origin_iff (x : Multiset K) :
    Rectangle.Origin i (D.prior t x).last ((D.prior t x).background (D.restOf t x)) ↔
    D.origin t i x := by
  simp only [Rectangle.Origin,D.prior_count,origin]
  constructor
  · rintro ⟨_,q,e⟩
    split at q
    · next a => exact ⟨a,q,fun j l h => by simpa [h] using e j l⟩
    contradiction
  rintro ⟨p,q,e⟩
  refine ⟨p.1.le,by rw [if_pos p,q],?_⟩
  intro j u
  split
  · exact e j u (by assumption)
  decide

theorem start_active {k l : K} {x : Multiset K} (o : D.origin t i x)
    (a : D.pending t k) (b : D.pending t l) (r : k ∈ (D.rect t i x).R)
    (s : l ∈ (D.rect t i x).S) : D.active t i k l x :=
  ⟨a,b,(((D.prior t x).permitted i k l (D.restOf t x)).mpr
    ⟨(D.origin_iff t i x).mpr o,r,s⟩).2⟩

theorem prior_old (x : Multiset K) (j : ℕ) :
    (D.prior t x).old j = if D.Seen t j then D.ask j else ∅ := rfl

theorem prior_exterior (c : D.Clean (t+1)) (x : Multiset K) (j : ℕ) :
    (D.prior t x).exterior (D.ask t) (D.restOf t x) j =
      if D.Seen t j then Poisson.count (D.ask j \ D.ask t) x else 2 := by
  have e : Poisson.count ((D.prior t x).old j ∩ D.ask t) (D.restOf t x) =
      Poisson.count ((D.prior t x).old j ∩ D.ask t) x := by
    rw [restOf,after,Poisson.count,Poisson.count,Multiset.filter_filter]
    exact congrArg Multiset.card (Multiset.filter_congr (fun _ _ =>
      ⟨fun p => p.1,fun p => ⟨p,D.subset c (mem_inter.mp p).2⟩⟩))
  have g := (D.prior t x).omitted (D.ask t) (D.restOf t x) j
  rw [e,D.prior_count,D.prior_old] at g
  by_cases a : D.Seen t j
  · rw [if_pos a,if_pos a,count_parts (D.ask j) (D.ask t)] at g
    rw [if_pos a]
    exact Nat.add_right_cancel g.symm
  simpa [a,Poisson.count] using g.symm

theorem short_iff (c : D.Clean (t+1)) (l : K) (x : Multiset K) (j : ℕ) :
    (D.prior t x).short (D.ask t) (D.restOf t x) l j ↔ D.short t l x j := by
  rw [Log.short,D.prior_count,D.prior_exterior t c,D.prior_old]
  by_cases a : D.Seen t j
  · have u : j ≤ (D.prior t x).last := a.1.le
    simp [short,a,u]
  simp [a,short]

theorem band_T (c : D.Clean (t+1)) {k : K} {x : Multiset K} :
    k ∈ (D.band t i x).T ↔
      k ∈ (D.rect t i x).R ∧ k ∉ D.ask t ∧ D.tight t k x := by
  simp only [band,Log.band,mem_filter,mem_sdiff,Log.pivotal,D.prior_count,
    D.prior_exterior t c,D.prior_old]
  refine ⟨fun ⟨⟨a,b⟩,q⟩ => ⟨a,b,?_⟩,fun ⟨a,b,g⟩ => ⟨⟨a,b⟩,?_⟩⟩
  · intro j h e f
    simpa [h] using q j h.1.le (by simp [h,e,f])
  intro j _ r
  by_cases h : D.Seen t j
  · simp only [if_pos h] at r ⊢
    exact g j h r.1 r.2
  simp [h] at r

variable {D t i} {x : Multiset K} {k l v : K} {j : ℕ}

theorem category_regular (c : D.Clean (t+1)) :
    D.category t l x = Exterior.admissible ↔ ∀ j, ¬ D.short t l x j := by
  simp only [category,Log.classify,Log.admissible,D.short_iff t c]
  split_ifs <;> simp_all

theorem category_special (c : D.Clean (t+1)) :
    D.category t l x = Exterior.special ↔
      (∃ j, D.short t l x j) ∧ ∃ v, D.available t v x ∧
        ∀ j, D.short t l x j → v ∈ D.ask j := by
  have q : (D.prior t x).uniqueOutside (D.ask t) (D.restOf t x) l ↔
      ∃ v, D.available t v x ∧ ∀ j, D.short t l x j → v ∈ D.ask j := by
    simp only [Log.uniqueOutside,D.short_iff t c]
    simp only [restOf,after,Multiset.mem_filter,memU]
    constructor
    · rintro ⟨v,⟨a,b⟩,e,g⟩
      exact ⟨v,⟨a,b,e⟩,fun j h => by simpa [D.prior_old,h.1] using g j h⟩
    rintro ⟨v,⟨a,b,e⟩,g⟩
    exact ⟨v,⟨a,b⟩,e,fun j h => by rw [D.prior_old,if_pos h.1]; exact g j h⟩
  rw [category,Log.classify]
  simp only [Log.admissible,D.short_iff t c,q]
  split_ifs <;> simp_all

omit [Fintype K] in
theorem short.shape (h : D.short t l x j) (e : Poisson.count (D.ask t) x ≤ 1) :
    Poisson.count (D.ask j) x = 2 ∧ Poisson.count (D.ask j \ D.ask t) x = 1 ∧
      Poisson.count (D.ask j ∩ D.ask t) x = 1 ∧ l ∉ D.ask j := by
  have u := (count_le (inter_subset_right (s₁:=D.ask j) (s₂:=D.ask t)) x).trans e
  have f := count_parts (D.ask j) (D.ask t) x
  obtain ⟨_,g,r⟩ := h
  split_ifs at r <;> first | omega | exact ⟨by omega,by omega,by omega,by assumption⟩

#print axioms band_T
#print axioms category_special
end
end Aloha.Tape
