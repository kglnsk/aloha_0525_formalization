import SlotRows

/-! A finite index for the directed roles of two labels at an old
origin. Positive entries of row three index the candidate vertices. -/
namespace Aloha
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

@[ext] structure Role (P : Type) (t : ℕ) where
  i : Fin t
  a : P
  b : P

namespace Role
variable {K P : Type} {t : ℕ}

def toProduct : Role P t ≃ Fin t × P × P where
  toFun := fun q => (q.i,q.a,q.b)
  invFun := fun p => ⟨p.1,p.2.1,p.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance [Fintype P] : Fintype (Role P t) := Fintype.ofEquiv _ toProduct.symm

theorem sum [Fintype P] (f : Role P t → ℝ) :
    ∑ q, f q = ∑ i, ∑ a, ∑ b, f ⟨i,a,b⟩ := by
  rw [← Fintype.sum_equiv toProduct.symm (fun p => f (toProduct.symm p)) f (fun _ => rfl)]
  simp_rw [Fintype.sum_prod_type]
  rfl

variable [Fintype P]

def eval (loc : P → K) (f : ℕ → K → K → Multiset K → ℝ) (q : Role P t) :=
  if q.a ≠ q.b then f q.i (loc q.a) (loc q.b) (others loc q.a q.b) else 0

theorem total (loc : P → K) (f : ℕ → K → K → Multiset K → ℝ) :
    Tape.totalRow t f (cloud univ loc) = ∑ q : Role P t, eval loc f q := by
  rw [Tape.totalRow,← Fin.sum_univ_eq_sum_range,sum]
  apply sum_congr rfl
  intro i _
  rw [pair_cloud]
  apply sum_congr rfl
  intro a _
  rw [show univ.erase a = univ.filter (fun b => a ≠ b) by ext; simp [ne_comm],sum_filter]
  rfl

end Role

structure Frame (P K : Type) (t : ℕ) where
  tape : Tape K
  loc : P → K
  w : K → ℝ
  wn : 0 ≤ w
  n : Profile

namespace Frame
variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} (A : Frame P K t)

abbrev H := A.tape.history A.loc
abbrev B := A.tape.ask t
abbrev a := A.tape.length t A.w
abbrev z := cloud univ A.loc

def Valid : Prop :=
  A.tape.Clean (t+1) ∧ A.tape.Matches t A.z ∧
  0 < A.a ∧ Scalar.Prices A.a (Scalar.budget A.a A.n) A.n

def value (q : Role P t) :=
  Role.eval A.loc (fun i => A.tape.thirdRow t i A.wn A.n) q

def positive (q : Role P t) := 0 < A.value q

abbrev rest (q : Role P t) := others A.loc q.a q.b
abbrev data (q : Role P t) := A.tape.slice t q.i A.wn (A.rest q)
abbrev kind (q : Role P t) := A.tape.category t (A.loc q.b) (A.rest q)
abbrev busy (q : Role P t) := A.tape.oneOther t (A.rest q)
abbrev acts (q : Role P t) :=
  A.tape.remote t q.i (A.loc q.a) (A.loc q.b) (A.rest q)

theorem values : A.tape.third t A.wn A.n A.z = ∑ q, A.value q :=
  Role.total _ _

theorem nonneg (q : Role P t) : 0 ≤ A.value q := by
  let v := A.data q
  have p := mul_nonneg v.ht (v.ht.trans v.rt)
  rw [value,Role.eval]
  split
  · rw [Tape.thirdRow]
    split
    · refine div_nonneg ?_ (by norm_num)
      unfold Slice.third
      split
      · split
        · exact div_nonneg (le_max_right _ _) p
        · exact div_nonneg (le_max_right _ _) p
        exact le_rfl
      exact div_nonneg (le_max_right _ _) p
    exact le_rfl
  exact le_rfl

variable {A} {q r : Role P t}

theorem positive.ne (p : A.positive q) : q.a ≠ q.b := by
  by_contra v
  simp [positive,value,Role.eval,v] at p

theorem positive.acts (p : A.positive q) : A.acts q := by
  by_contra v
  change ¬ A.tape.remote t q.i (A.loc q.a) (A.loc q.b) (others A.loc q.a q.b) at v
  simp [positive,value,Role.eval,p.ne,Tape.thirdRow,v] at p

theorem positive.price (p : A.positive q) :
    A.value q = (A.data q).third A.n (A.busy q) (A.kind q) / 2 := by
  rw [value,Role.eval,if_pos p.ne,Tape.thirdRow,if_pos p.acts]

theorem positive.left (p : A.positive q) : 0 < (A.data q).t := by
  refine lt_of_le_of_ne (A.data q).ht ?_
  intro e
  have g : 0 < A.value q := p
  rw [p.price] at g
  unfold Slice.third at g
  split at g
  · split at g <;> simp [Shape.rate,← e] at g
  simp [Shape.rate,← e] at g

def positive.geom (p : A.positive q) : Pricing.Geometry A.a := (A.data q).vertex p.left

theorem positive.live (p : A.positive q) (v : A.Valid) : Live A.H t q.i q.a q.b :=
  (v.2.1.active (v.1.mono (by omega)) p.ne).mp p.acts.active

theorem positive.unique (p : A.positive q) (g : A.positive r) (v : A.Valid)
    (e : q.a = r.a) : q = r := by
  have h := (g.live v).start
  rw [← e] at h
  obtain ⟨a,b⟩ := (p.live v).start.unique h
  exact Role.ext (Fin.ext a) e b

theorem positive.count (p : A.positive q) :
    arity A.H t = Poisson.count A.B (A.rest q) := by
  rw [← Tape.count_history,← others_eq A.loc p.ne,count_one,count_one,
    if_neg p.acts.out.1,if_neg p.acts.out.2]
  simp [B,rest]

theorem positive.small (p : A.positive q) : arity A.H t ≤ 1 :=
  p.count.trans_le p.acts.1.2.2.2

theorem positive.busy (p : A.positive q) : A.busy q = decide (arity A.H t = 1) := by
  rw [p.count]
  rfl

theorem positive.category (p : A.positive q) (v : A.Valid) :
    A.kind q = Exterior.admissible ∨ A.kind q = Exterior.special := by
  by_cases e : Poisson.count A.B (A.rest q) = 0
  · have e' : A.tape.Clean (t+1) → A.kind q = Exterior.admissible := fun c =>
      (A.tape.prior t (A.rest q)).empty_class _ _ ((A.tape.rest_count c _).trans e) _
    exact .inl (e' v.1)
  have g : 0 < A.value q := p
  have b : A.busy q = true := by
    rw [p.busy,p.count,decide_eq_true_eq]
    have := p.acts.1.2.2.2
    exact le_antisymm this (Nat.one_le_iff_ne_zero.mpr e)
  rw [p.price,b] at g
  cases h : A.kind q
  · exact .inl rfl
  · exact .inr rfl
  simp [Slice.third,h] at g

#print axioms positive.unique
end Frame
end
end Aloha
