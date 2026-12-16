import Packed

namespace Aloha.Bern
set_option exponentiation.threshold 2048

theorem maskSound {s n : Nat} (h : (s &&& mask n) = 0) : smallDigits s n = true := by
  have hp : 0 < half := by decide +kernel
  have hB : half < radix := by unfold radix; omega
  have bp := Nat.lt_trans hp hB
  have eq : radix = 2^1024 := by decide +kernel
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    have bits : s%radix &&& half = 0 := by
      have m := congrArg (fun x => x % radix) h
      change (s &&& mask (k+1)) % radix = 0 % radix at m
      have t : (s &&& mask (k+1)) % radix = s % radix &&& mask (k+1) % radix := by
        rw [eq,Nat.and_mod_two_pow]
      rwa [t,mask,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB,Nat.zero_mod] at m
    have low : s%radix < half := by
      have r : (s%radix)/half < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (Nat.mod_lt _ bp)
      have v := congrArg (fun x => x.testBit 1023) bits
      change (s%radix &&& half).testBit 1023 = Nat.testBit 0 1023 at v
      rw [Nat.testBit_and,show half.testBit 1023 = true from Nat.testBit_two_pow_self,
        Bool.and_true,Nat.zero_testBit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at v
      change ¬ (s%radix)/half%2 = 1 at v
      by_cases e : s%radix < half
      · exact e
      have o := (Nat.one_le_div_iff hp).mpr (Nat.le_of_not_gt e)
      omega
    have top : s/radix &&& mask k = 0 := by
      have m := congrArg (fun x => x / radix) h
      change (s &&& mask (k+1)) / radix = 0 / radix at m
      have t : (s &&& mask (k+1)) / radix = s / radix &&& mask (k+1) / radix := by
        rw [eq,Nat.and_div_two_pow]
      rwa [t,mask,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hB,Nat.zero_add,Nat.zero_div] at m
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true low,ih top⟩

end Aloha.Bern
