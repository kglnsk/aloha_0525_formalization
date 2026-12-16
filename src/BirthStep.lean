import BirthOrders

/-! Characterization of a new active order by a single deletion.
At birth the long side is the whole request and its excess is empty. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Shape Reference.Word
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] {D : Tape K} {t : ℕ} {k l : K} {x : Multiset K}
  {W : Reference.Word K J I}

theorem birth_iff (c : D.Clean (t+1)) (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) :
    D.active (t+1) t k l x ↔
      k ∈ D.ask t ∧ l ∈ D.ask t ∧ Poisson.count (D.ask t) x = 0 ∧ D.collisions t (l ::ₘ x) := by
  rw [D.active_iff]
  constructor
  · rintro ⟨_,_,_,a,b,e,f,_⟩
    rw [count_one,count_one,if_pos a,if_pos b] at e
    refine ⟨a,b,by omega,?_⟩
    intro j h
    have q : D.Seen (t+1) j := ⟨Nat.lt_succ_of_lt h.1,h.2⟩
    have r := (m j q.1).mp q.2
    have g := f j h.1 q
    rw [count_one] at r g
    by_cases v : k ∈ D.ask j
    · specialize g v
      rw [if_pos v] at r g
      omega
    simpa [v] using r
  rintro ⟨a,b,e,f⟩
  have two : Poisson.count (D.ask t) (k ::ₘ l ::ₘ x) = 2 := by
    rw [count_one,count_one,if_pos a,if_pos b,e]
  have h := (m t (by omega)).mpr two.ge
  refine ⟨pending.step.mpr ⟨c.queried a (by omega),by tauto⟩,
    pending.step.mpr ⟨c.queried b (by omega),by tauto⟩,⟨by omega,h⟩,a,b,two,?_,?_⟩
  · intro j u v p
    have := f j ⟨u,v.2⟩
    rw [count_one,if_pos p]
    omega
  intro j u v
  have := v.1
  omega

theorem birth_sides (p : D.Represents t W) (h : D.busy t)
    (e : Poisson.count (D.ask t) x = 0) (f : D.collisions t (l ::ₘ x)) :
    (D.rect (t+1) t x).R = D.ask t ∧ (D.rect (t+1) t x).E = ∅ ∧
    (D.rect (t+1) t x).S = (W.window x).E ∩ D.ask t := by
  have g : ∀ j, D.Seen t j → 1 ≤ Poisson.count (D.ask j) x := by
    intro j q
    have u := f j q
    rw [count_one] at u
    split at u <;> omega
  have b : D.outer (t+1) x = D.ask t := by
    ext k
    rw [D.outer_next,D.mem_outer]
    exact ⟨fun y => y.2 h e,fun q => ⟨fun j u z => False.elim (by have := g j u; omega),
      fun _ _ => q⟩⟩
  have r : (D.rect (t+1) t x).R = D.ask t := by
    apply Subset.antisymm (D.rect_sub.trans b.subset)
    intro k q
    rw [D.mem_R,D.seen_succ]
    refine ⟨?_,fun _ _ => q⟩
    intro j u v
    have := g j u
    have := u.1
    omega
  refine ⟨r,by rw [rect_E,b,r,sdiff_self]; rfl,?_⟩
  ext k
  rw [D.S_next,D.mem_S,mem_inter,Window.memE,Reference.Word.window_open,
    add_comm,Multiset.singleton_add,p.known]
  simp only [h,e,zero_le,forall_const]
  refine and_congr_left fun _ => ?_
  constructor
  · intro u j q
    have l := g j q
    rw [count_one]
    by_cases v : Poisson.count (D.ask j) x ≤ 1
    · rw [if_pos (u j q v)]
      omega
    omega
  intro u j q v
  have r := u j q
  rw [count_one] at r
  split at r <;> first | assumption | omega

theorem new_price (p : D.Represents t W) (c : D.Clean (t+1))
    (h : D.busy t) (e : Poisson.count (D.ask t) x = 0) (f : D.collisions t (l ::ₘ x))
    (w : K → ℝ) :
    (D.rect (t+1) t x).price (part w (D.U (t+1))) =
      value (len (part w (D.ask t)) (W.window x).E) (size (part w (D.ask t))) 0 := by
  obtain ⟨r,d,s⟩ := birth_sides p h e f
  rw [Box.price,r,d,s,D.next_busy h,len_part,len_part,len_part,len_part,part_size,
    inter_eq_left.mpr (D.subset c),
    inter_eq_left.mpr (inter_subset_right.trans (D.subset c))]
  simp [len]

theorem new_value (p : D.Represents t W) (c : D.Clean (t+1))
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) (w : K → ℝ) :
    D.valueAt (t+1) t w k l x =
      if k ∈ D.ask t ∧ l ∈ D.ask t then
        (W.window (before (D.ask t) x)).birthOrder (part w (D.ask t)) k l (after (D.ask t) x)
      else 0 := by
  have g : after (D.ask t) x = 0 ↔ Poisson.count (D.ask t) x = 0 := Multiset.card_eq_zero.symm
  by_cases q : k ∈ D.ask t ∧ l ∈ D.ask t
  · rw [if_pos q,Window.birthOrder,valueAt]
    by_cases v : Poisson.count (D.ask t) x = 0
    · have r : before (D.ask t) x = x := by
        have j := split_hidden (D.ask t) x
        rwa [g.mpr v,add_zero] at j
      have u : (W.window (before (D.ask t) x)).accepts {l} ↔ D.collisions t (l ::ₘ x) := by
        rw [r,Reference.Word.window_open,add_comm,Multiset.singleton_add,p.known]
      by_cases a : D.collisions t (l ::ₘ x)
      · have d := (birth_iff c m).mpr ⟨q.1,q.2,v,a⟩
        have y := ((D.active_iff _ _ _ _ _).mp d).2.2.1.2
        rw [if_pos d,if_pos (And.intro (g.mpr v) (u.mpr a)),r,new_price p c y v a]
      rw [if_neg (mt (birth_iff c m).mp (by tauto)),if_neg (fun z => a (u.mp z.2))]
    rw [if_neg (mt (birth_iff c m).mp (by tauto)),if_neg (fun z => v (g.mp z.1))]
  rw [if_neg q,valueAt,if_neg (mt (birth_iff c m).mp (by tauto))]

theorem new_orders (p : D.Represents t W) (c : D.Clean (t+1))
    (m : D.Matches (t+1) x) (w : K → ℝ) :
    pairs (D.valueAt (t+1) t w) x = W.newPairs w (D.ask t) x := by
  rw [W.birth_orders]
  apply pairs_congr
  rintro k l y rfl
  exact new_value p c m w

#print axioms new_orders
end
end Aloha.Tape
