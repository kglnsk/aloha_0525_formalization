import PackedMeaning

/-! No underflow or carry is hidden by the packing. At step k all
lower digits have been proved nonnegative. The next digit is known
to have magnitude less than half the radix and its residue lies in
the lower half. Consequently the digit too is nonnegative. -/
namespace Aloha.Bern

def digit (k : ℕ) (u : Term) : ℤ := if index u = k then u.c else 0
def tailCode (k : ℕ) (u : Term) : ℤ :=
  if k ≤ index u then u.c*(radix:ℤ)^(index u-k) else 0

def coeff (L : List Term) (k : ℕ) := (L.map (digit k)).sum
def rest (L : List Term) (k : ℕ) := (L.map (tailCode k)).sum

theorem coeffBound (L : List Term) (k : ℕ) : (coeff L k).natAbs ≤ (L.map size).sum := by
  induction L with
  | nil => simp [coeff]
  | cons u us ih =>
    rw [coeff,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add _ ih
    unfold digit size
    split <;> simp

theorem rest0 (L : List Term) : rest L 0 = (L.map code).sum := by
  have h : tailCode 0 = code := by funext u; simp [tailCode,code]
  rw [rest,h]

theorem nextRest (L : List Term) (k : ℕ) :
    rest L k = coeff L k + (radix:ℤ) * rest L (k+1) := by
  unfold rest coeff
  rw [← List.sum_map_mul_left,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  unfold digit tailCode
  rcases Nat.lt_trichotomy (index u) k with h|h|h
  · simp [Nat.not_le.mpr h,show ¬k+1 ≤ index u by omega,h.ne]
  · simp [h]
  · simp only [if_pos (show k ≤ index u by omega),if_neg h.ne',zero_add,
      if_pos (show k+1 ≤ index u by omega)]
    rw [show index u-k = index u-(k+1)+1 by omega,pow_succ]
    ring

theorem signedDigit {d m : ℤ} {s : ℕ} (h : (s:ℤ) = d+radix*m) (hd : d.natAbs < half)
    (low : s%radix < half) : 0 ≤ d ∧ ((s/radix:ℕ):ℤ) = m := by
  have B : (radix:ℤ) = 2*half := by unfold radix; push_cast; rfl
  have H : 0 < (half:ℤ) := by norm_num [half]
  have low' : d % (radix:ℤ) < half := by
    have q : ((s%radix:ℕ):ℤ) < half := by exact_mod_cast low
    rwa [Int.natCast_emod,h,Int.add_mul_emod_self_left] at q
  have dn : 0 ≤ d := by
    by_contra n
    have u : d + (radix:ℤ)*1 < radix := by linarith
    have l : (half:ℤ) ≤ d + (radix:ℤ)*1 := by rw [mul_one]; omega
    have e := Int.emod_eq_of_lt (H.le.trans l) u
    rw [Int.add_mul_emod_self_left] at e
    exact (not_lt.mpr l) (e ▸ low')
  refine ⟨dn,?_⟩
  rw [Int.natCast_ediv,h,Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt dn (by omega),zero_add]

theorem digits {L : List Term} (bd : (L.map size).sum < half) (k : ℕ) {s n : ℕ}
    (h : (s:ℤ) = rest L k) (p : smallDigits s n = true) :
    ∀ j, k ≤ j → j < k+n → 0 ≤ coeff L j := by
  induction n generalizing k s with
  | zero => intro j a b; omega
  | succ n ih =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp p
    have d := signedDigit (h.trans (nextRest L k)) ((coeffBound L k).trans_lt bd)
      (of_decide_eq_true l)
    intro j jl ju
    rcases jl.eq_or_lt with e|e
    · rw [← e]; exact d.1
    · exact ih (k+1) d.2 r j e (by omega)

#print axioms digits
end Aloha.Bern
