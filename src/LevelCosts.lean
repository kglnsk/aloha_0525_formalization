import OldVolumes
/-! An upper envelope on selected population levels. Cells of zero
intensity impose no pointwise conditions. -/
namespace Aloha.Poisson
open Geometry Finset
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w v : K → ℝ} {f g l t : Multiset K → ℝ}

theorem levels (wn : 0 ≤ w) (b : Bdd f) (c : Bdd g) (d : Bdd l)
    (i j : ℕ) (p : ∀ x, lives w x →
      f x ≤ (if x.card = i then g x else 0) + (if x.card = j then l x else 0)) :
    U w f ≤ vol w i g + vol w j l := by
  let a := c.ite (bdd_const 0) (fun x => x.card = i)
  let e := d.ite (bdd_const 0) (fun x => x.card = j)
  exact (U_mono wn b (a.add e) p).trans_eq (by
    rw [U_plus wn a e,fixed_n wn,fixed_n wn])

theorem scaled_levels (wn : 0 ≤ w) (b : Bdd f) (c : Bdd g) (d : Bdd l) (e : Bdd t)
    (i j : ℕ) (z : ℝ) (p : ∀ x, lives w x →
      f x + z*t x ≤ (if x.card = i then g x else 0) + (if x.card = j then l x else 0)) :
    U w f + z*U w t ≤ vol w i g + vol w j l := by
  rw [← U_mul,← U_plus wn b ((bdd_const _).mul e)]
  exact levels wn (b.add ((bdd_const z).mul e)) c d i j p

theorem later_levels (wn : 0 ≤ w) (b : Bdd f) (c : Bdd g) (d : Bdd l) (e : Bdd t)
    (z : ℝ) (p : ∀ x, lives w x →
      f x + (if 2 ≤ x.card then z else 0)*t x ≤
        (if x.card = 2 then g x else 0) + (if x.card = 3 then l x else 0)) :
    U w f + z*rest w t ≤ vol w 2 g + vol w 3 l := by
  have a : ∀ k, (if 2 ≤ k then z else 0) = byCount 0 0 z k := by
    intro k
    unfold byCount
    split_ifs <;> first | rfl | omega
  simp only [a] at p
  have h := levels wn (b.add ((bdd_byCount 0 0 z Multiset.card).mul e)) c d 2 3 p
  rw [U_plus wn b ((bdd_byCount 0 0 z Multiset.card).mul e),weighted wn e] at h
  simpa only [zero_mul,zero_add] using h

theorem bdd_level (vn : 0 ≤ v) (b : Bdd f) (j : ℕ) :
    Bdd (fun x => vol v j (fun y => f (x+y))) := by
  obtain ⟨B,h,p⟩ := b
  exact ⟨B*coeff (size v) j,
    by have := size_nn vn; unfold coeff; positivity,fun x => vol_bound vn (fun y => p (x+y)) _⟩

omit [Fintype K] in
theorem part_live {S : Finset K} {x : Multiset K}
    (l : lives (part w S) x) : lives w x := by
  intro k hk z
  exact l k hk (by simp [part,z])

omit [Fintype K] in
theorem outside_live {A : K → Prop} {x : Multiset K}
    (l : lives (outside w A) x) : lives w x := by
  intro k hk z
  exact l k hk (by simp [outside,z])

omit [Fintype K] in
theorem outside_avoids {A : K → Prop} {x : Multiset K}
    (l : lives (outside w A) x) : avoids A x :=
  fun k hk t => l k hk (if_pos t)

omit [Fintype K] in
theorem inside_back {S : Finset K} {x y : Multiset K}
    (ix : lives (part w S) x) (oy : lives (outside w (· ∈ S)) y) :
    (x+y).filter (· ∈ S) = x := by
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr (part_mem ix),
    Multiset.filter_eq_nil.mpr (outside_avoids oy),add_zero]

end
end Aloha.Poisson
