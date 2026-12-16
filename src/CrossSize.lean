import CrossWord

/-! Uniform bounds for both sides of the comparison. A selected
position must belong to a small old query or to a current query of
multiplicity at most three. -/
namespace Aloha.Poisson
open Finset Geometry
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K]

omit [Fintype K] in
theorem pick_supported {f : K → Multiset K → ℝ} {x : Multiset K}
    (h : pick f x ≠ 0) : ∃ k ∈ x, f k (x.erase k) ≠ 0 := by
  by_contra! p
  apply h
  exact (pick_congr (g:=fun _ _ => 0) p).trans (pick_nil x)

theorem pairs_guarded (s : Finset I) (S : I → Finset K) (m : ℕ)
    {f : K → K → Multiset K → ℝ} (b : ∀ k j, Bdd (f k j)) (n : ∀ k j x, 0 ≤ f k j x)
    (q : ∀ k j x, f k j x ≠ 0 →
      (∃ i ∈ s, k ∈ S i ∧ count (S i) (k ::ₘ j ::ₘ x) ≤ m) ∧
      (∃ i ∈ s, j ∈ S i ∧ count (S i) (k ::ₘ j ::ₘ x) ≤ m)) : Bdd (pairs f) := by
  have g (k : K) : Bdd (pick (f k)) := by
    have e : Bdd (fun p : K × Multiset K => f k p.1 p.2) :=
      Bdd.supplied (f:=fun j (p : K × Multiset K) => f k j p.2)
        (fun j => (b k j).comp Prod.snd) Prod.fst
    obtain ⟨C,c,h⟩ := e
    apply pick_guarded s S m c (fun j x => ⟨n k j x,(abs_le.mp (h (j,x))).2⟩)
    intro j x l
    obtain ⟨i,u,v,r⟩ := (q k j x l).2
    rw [count_one] at r
    exact ⟨i,u,v,by omega⟩
  have e : Bdd (fun p : K × Multiset K => pick (f p.1) p.2) :=
    Bdd.supplied (f:=fun k (p : K × Multiset K) => pick (f k) p.2)
      (fun k => (g k).comp Prod.snd) Prod.fst
  obtain ⟨C,c,h⟩ := e
  apply pick_guarded s S m c (fun k x => ⟨pick_nn (n k) x,(abs_le.mp (h (k,x))).2⟩)
  intro k x l
  obtain ⟨j,u,r⟩ := pick_supported l
  have a := (q k j _ r).1
  rwa [Multiset.cons_erase u] at a

end
end Aloha.Poisson
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (D t)

theorem crossSource_bdd (w : K → ℝ) (n : Profile) (k l : K) : Bdd (D.crossSource t w n k l) :=
  (Bdd.finite (D.shape t) (fun C => C.source w (len w (D.ask t)) n k l)).ite
    (bdd_const 0) (D.markPair t k l)

theorem crossPair_bdd (w : K → ℝ) (n : Profile) (k l : K) : Bdd (D.crossPair t w n k l) :=
  Bdd.finite (D.shape t) (fun C => C.target w (len w (D.ask t)) n k l)

theorem crossSingle_bdd (w : K → ℝ) (n : Profile) (k : K) : Bdd (D.crossSingle t w n k) :=
  Bdd.finite (D.shape t) (fun C => C.single w (len w (D.ask t)) n k)

theorem source_total_bdd (wn : 0 ≤ w) (n : Profile) : Bdd (pairs (D.crossSource t w n)) := by
  apply pairs_guarded (range t) D.ask 2 (D.crossSource_bdd t w n) (D.crossSource_nn wn t n)
  intro k l z h
  have y : D.markPair t k l z := by_contra fun a => h (if_neg a)
  obtain ⟨⟨i,g,m,q⟩,j,f,u,r⟩ := y
  exact ⟨⟨i,mem_range.mpr g,m,q.le⟩,⟨j,mem_range.mpr f,u,r.le⟩⟩

theorem pair_total_bdd (w : K → ℝ) (n : Profile) : Bdd (pairs (D.crossPair t w n)) := by
  apply pairs_guarded {t} D.ask 3 (D.crossPair_bdd t w n)
    (fun k l z => (D.shape t z).target_nn _ _ _ k l)
  intro k l z h
  obtain ⟨p,a,b,_⟩ := pair_support h
  have r : Poisson.count (D.ask t) (k ::ₘ l ::ₘ z) ≤ 3 := by
    have := p.2.1
    rw [count_one,count_one,if_pos a,if_pos b]
    omega
  exact ⟨⟨t,mem_singleton_self _,a,r⟩,⟨t,mem_singleton_self _,b,r⟩⟩

theorem single_total_bdd (wn : 0 ≤ w) (n : Profile) : Bdd (pick (D.crossSingle t w n)) := by
  have e : Bdd (fun p : K × Multiset K => D.crossSingle t w n p.1 p.2) :=
    Bdd.supplied (f:=fun k (p : K × Multiset K) => D.crossSingle t w n k p.2)
      (fun k => (D.crossSingle_bdd t w n k).comp Prod.snd) Prod.fst
  obtain ⟨C,c,h⟩ := e
  apply pick_limited (D.ask t) 2 c (fun k x => ⟨(D.shape t x).single_nn _ _ _ (len_nn wn _) k,
    (abs_le.mp (h (k,x))).2⟩)
  intro k x l
  obtain ⟨_,u,f,_⟩ := single_support l
  rw [count_one,u,if_pos f]
  exact ⟨f,le_refl _⟩

theorem crossBill_bdd (wn : 0 ≤ w) (n : Profile) : Bdd (D.crossBill t w n) :=
  (D.pair_total_bdd t w n).add (D.single_total_bdd t wn n)

#print axioms source_total_bdd
#print axioms crossBill_bdd
end
end Aloha.Tape
