import ScriptBins

/-! A selected Poisson component is independent of every statistic
unchanged by adding packets from that component. We will apply this
both to disjoint copies and to the fresh input added between phases. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable [Fintype K] [Fintype X] {w : K → ℝ} {a b : X → ℝ}

def Embedded (a : X → ℝ) (w : K → ℝ) (e : K → X) :=
  ∀ f : X → ℝ, ∑ i, a i * f i = ∑ k, w k * f (e k)

theorem Embedded.mass {e : K → X} (h : Embedded a w e) :
    size a = size w := by simpa [size] using h (fun _ => 1)

theorem Embedded.volume {e : K → X} (h : Embedded a w e) (n : ℕ) (f : Multiset X → ℝ) :
    vol a n f = vol w n (fun x => f (x.map e)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [vol,vol,h]
    simp only [Multiset.map_cons]
    congr 1
    exact sum_congr rfl fun k _ => by rw [ih]

theorem Embedded.average {e : K → X} (h : Embedded a w e) (f : Multiset X → ℝ) :
    avg a f = avg w (fun x => f (x.map e)) := by
  simp only [avg,h.mass,U,h.volume]

omit [Fintype X] [Fintype K] in
theorem recover (p : X → Option K) (e : K → X) (h : ∀ k, p (e k) = some k)
    (x : Multiset K) : (x.map e).filterMap p = x := by
  rw [Multiset.filterMap_map,show p ∘ e = some from funext h,Multiset.filterMap_some]

omit [Fintype X] [Fintype K] in
theorem invisible (p : X → Option K) (off : ∀ i, b i ≠ 0 → p i = none)
    {x : Multiset X} (l : lives b x) : x.filterMap p = 0 := by
  induction x using Multiset.induction_on with
  | empty => rfl
  | cons i x ih =>
    rw [Multiset.filterMap_cons_none _ _ (off i (l _ (Multiset.mem_cons_self _ _)))]
    exact ih fun _ m => l _ (Multiset.mem_cons_of_mem m)

theorem part_product {e : K → X} (an : 0 ≤ a) (bn : 0 ≤ b) (h : Embedded a w e)
    (p : X → Option K) (ret : ∀ k, p (e k) = some k)
    (off : ∀ i, b i ≠ 0 → p i = none)
    {f : Multiset K → ℝ} {g : Multiset X → ℝ} (hf : Bdd f) (hg : Bdd g)
    (invar : ∀ (x : Multiset K) y, g (x.map e + y) = g y) :
    avg (a+b) (fun z => f (z.filterMap p) * g z) = avg w f * avg b g := by
  have t := (hf.comp (fun z : Multiset X => z.filterMap p)).mul hg
  rw [avg_split an bn t,h.average,← avg_mul_right]
  congr 1
  funext x
  rw [← avg_mul]
  unfold avg
  congr 1
  apply U_congr bn
  intro y l
  rw [Multiset.filterMap_add,recover p e ret,invisible p off l,add_zero,invar]

theorem part_mean {e : K → X} (an : 0 ≤ a) (bn : 0 ≤ b) (h : Embedded a w e)
    (p : X → Option K) (ret : ∀ k, p (e k) = some k)
    (off : ∀ i, b i ≠ 0 → p i = none)
    {f : Multiset K → ℝ} (hf : Bdd f) :
    avg (a+b) (fun z => f (z.filterMap p)) = avg w f := by
  simpa only [avg_const,mul_one] using
    part_product an bn h p ret off hf (bdd_const 1) (fun _ _ => rfl)

#print axioms part_product
end
end Aloha.Access
