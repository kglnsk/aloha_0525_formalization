import ReplicaLaw
import RoughBound

/-! A block packages a finite alphabet, a Poisson intensity and a
stopped script. Gain is 40 times deliveries minus 21 times duration.
Fresh input can be put aside for a later phase at no time cost. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

namespace Script
variable (s : Script K)

def gain (x : Multiset K) := 40 * s.delivered x - 21 * s.time x

theorem gain_bdd : Bdd s.gain :=
  ((bdd_const _).mul s.wins_bdd).sub ((bdd_const _).mul s.time_bdd)

theorem gain_seq (t : Script K) (x : Multiset K) :
    (s.seq t).gain x = s.gain x + t.gain (s.rest x) := by
  simp only [gain,delivered_seq,time_seq]; ring

theorem gain_bins {I : Type} [Fintype I] :
    (s.allBins I).gain = together I s.gain := by
  funext x
  simp only [gain,delivered_binned,time_binned,together,mul_sum,sum_sub_distrib]

theorem gain_mean [Fintype K] {w : K → ℝ} (wn : 0 ≤ w) :
    avg w s.gain = 40 * avg w s.delivered - 21 * avg w s.time := by
  unfold gain
  rw [avg_sub wn ((bdd_const _).mul s.wins_bdd) ((bdd_const _).mul s.time_bdd),
    avg_mul,avg_mul]

end Script

structure Block where
  Key : Type
  finite : Fintype Key
  w : Key → ℝ
  wn : 0 ≤ w
  play : Script Key

attribute [instance] Block.finite

namespace Block
variable (P : Block)

def mass := size P.w
def duration := avg P.w P.play.time
def successes := avg P.w P.play.delivered
def residual := P.mass - P.successes
def gain := avg P.w P.play.gain
def fluctuation := variance P.w P.play.delivered

theorem mass_nn : 0 ≤ P.mass := size_nn P.wn
theorem duration_nn : 0 ≤ P.duration := avg_nn P.wn P.play.time_nn
theorem successes_nn : 0 ≤ P.successes := avg_nn P.wn P.play.wins_nn
theorem residual_nn : 0 ≤ P.residual := sub_nonneg.mpr (P.play.mean_le P.wn)
theorem fluctuation_nn : 0 ≤ P.fluctuation := avg_nn P.wn fun _ => sq_nonneg _

theorem gain_eq : P.gain = 40 * P.successes - 21 * P.duration := P.play.gain_mean P.wn

theorem rough [Schedule] : P.gain ≤ 21 + 44 * P.residual := by
  have t := P.play.rough P.wn
  unfold Script.allowanceCost at t
  rw [gain_eq]
  unfold residual successes duration mass
  linarith only [t]

def replicate (n : ℕ) : Block where
  Key := Fin n × P.Key
  finite := inferInstance
  w := copies (Fin n) P.w
  wn := copies_nn _ P.wn
  play := P.play.allBins (Fin n)

@[simp] theorem replicate_mass (n : ℕ) : (P.replicate n).mass = n * P.mass := by
  simpa only [Fintype.card_fin] using! copies_mass (Fin n) P.w

@[simp] theorem replicate_gain (n : ℕ) : (P.replicate n).gain = n * P.gain := by
  simpa only [Fintype.card_fin,← Script.gain_bins] using! together_mean (Fin n) P.wn P.play.gain_bdd

theorem replica_delivered (n : ℕ) :
    (P.play.allBins (Fin n)).delivered = together (Fin n) P.play.delivered :=
  funext P.play.delivered_binned

@[simp] theorem replicate_successes (n : ℕ) :
    (P.replicate n).successes = n * P.successes := by
  simpa only [Fintype.card_fin,← P.replica_delivered] using! together_mean (Fin n) P.wn P.play.wins_bdd

@[simp] theorem replicate_residual (n : ℕ) : (P.replicate n).residual = n * P.residual := by
  rw [residual,residual,replicate_mass,replicate_successes,mul_sub]

@[simp] theorem replicate_fluctuation (n : ℕ) :
    (P.replicate n).fluctuation = n * P.fluctuation := by
  simpa only [Fintype.card_fin,← P.replica_delivered] using! together_var (Fin n) P.wn P.play.wins_bdd

end Block

/-- Add an independent untouched Poisson input of prescribed mean. -/
theorem Block.pad (P : Block) {R : ℝ} (p : P.residual ≤ R) :
    ∃ B : Block, B.gain = P.gain ∧ B.residual = R := by
  let a := fun k : Option P.Key => k.elim 0 P.w
  let b := fun k : Option P.Key => k.elim (R - P.residual) (fun _ => 0)
  have an : 0 ≤ a := by rintro (_|k); exact le_rfl; exact P.wn k
  have bn : 0 ≤ b := by rintro (_|k); exact sub_nonneg.mpr p; exact le_rfl
  have h : Embedded a P.w some := by
    intro f; simp [a,Fintype.sum_option]
  have g : size b = R - P.residual := by simp [size,b,Fintype.sum_option]
  let B : Block := ⟨Option P.Key,inferInstance,a+b,add_nonneg an bn,P.play.pull id⟩
  have m (f : Multiset P.Key → ℝ) (hf : Bdd f) :
      avg (a+b) (fun x => f (x.filterMap id)) = avg P.w f := by
    apply part_mean an bn h id (fun _ => rfl) _ hf
    rintro (_|j) u
    · rfl
    exact (u rfl).elim
  have d : B.successes = P.successes := by
    unfold successes
    simp only [B,funext (P.play.delivered_pull (id : Option P.Key → Option P.Key))]
    exact m _ P.play.wins_bdd
  have t : B.duration = P.duration := by
    unfold duration
    simp only [B,funext (P.play.time_pull (id : Option P.Key → Option P.Key))]
    exact m _ P.play.time_bdd
  refine ⟨B,by rw [B.gain_eq,d,t,P.gain_eq],?_⟩
  rw [Block.residual,d,show B.mass = size (a+b) from rfl,size_add,h.mass,g]
  unfold Block.residual Block.mass
  ring

#print axioms Block.pad
#print axioms Block.rough
end
end Aloha.Access
