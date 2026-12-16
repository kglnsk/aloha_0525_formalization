import PackedMeaning
import Matrices

/-! Arithmetic in the unnormalized Bernstein basis. Addition raises
both bidegrees to their componentwise maximum and uses a common denominator. -/
namespace Aloha.Bern
open Aloha.Matrix
noncomputable section

def scaleOne (n : ℕ) : Pack := ⟨0,0,n,n,n⟩
def minusOne : Pack := ⟨0,0,-1,1,1⟩
def combine (a b : Pack) : Pack := ⟨a.dx,a.dy,a.z+b.z,a.mass+b.mass,a.den⟩

variable {a b : Pack} {x y r s : ℝ}

theorem scaleVal (x y : ℝ) {k : ℕ} (p : 0 < k) : Represents x y (scaleOne k) 1 := by
  refine ⟨p,[⟨0,0,k⟩],?_,?_,?_,?_⟩ <;> simp [inside,scaleOne,code,index,size,value,weight]

theorem minusVal (x y : ℝ) : Represents x y minusOne (-1) := by
  refine ⟨Nat.one_pos,[⟨0,0,-1⟩],?_,?_,?_,?_⟩ <;>
    simp [inside,minusOne,code,index,size,value,weight]

theorem Represents.neg (p : Represents x y a r) : Represents x y (-a) (-r) := by
  have v := p.mul (minusVal x y)
  rw [mul_neg_one,show a*minusOne = -a by
    change Bern.mul a minusOne = Bern.neg a
    simp [Bern.mul,minusOne,Bern.neg]] at v
  exact v

theorem Represents.expand (p : Represents x y a r) (u v : ℕ) :
    Represents x y (expand a u v) r := by
  have h := (p.mul ((unityXval x y).pow u)).mul ((unityYval x y).pow v)
  rw [one_pow,one_pow,mul_one,mul_one,show a*unityX^u*unityY^v = Bern.expand a u v by
    change Bern.mul (Bern.mul a (power unityX u)) (power unityY v) = _
    simp [Bern.mul,power,unityX,unityY,Bern.expand]] at h
  exact h

theorem Represents.combine (p : Represents x y a r) (q : Represents x y b s)
    (dx : a.dx = b.dx) (dy : a.dy = b.dy) (dn : a.den = b.den) :
    Represents x y (combine a b) (r+s) := by
  obtain ⟨pd,l,pl,pc,pn,pv⟩ := p
  obtain ⟨_,m,ql,qc,qn,qv⟩ := q
  refine ⟨pd,l++m,?_,?_,?_,?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact pl u h
    · have e := ql u h
      unfold inside at e
      rw [← dx,← dy] at e
      exact e
  · simp only [List.map_append,List.sum_append,pc,qc,Bern.combine]
  · simp only [List.map_append,List.sum_append,pn,qn,Bern.combine]
  · rw [← dx,← dy,← dn] at qv
    simp only [Bern.combine,List.map_append,List.sum_append,pv,qv,mul_add]

theorem Represents.join (p : Represents x y a r) (q : Represents x y b s)
    (dx : a.dx = b.dx) (dy : a.dy = b.dy) : Represents x y (join a b) (r+s) := by
  let g := a.den.gcd b.den
  let i := b.den/g
  let j := a.den/g
  have la : g ∣ a.den := Nat.gcd_dvd_left _ _
  have lb : g ∣ b.den := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ p.1
  have j0 : 0 < j := Nat.div_pos (Nat.le_of_dvd p.1 la) gp
  have i0 : 0 < i := Nat.div_pos (Nat.le_of_dvd q.1 lb) gp
  have d : a.den*i = b.den*j := by
    calc
      _ = (g*j)*i := by rw [show g*j = a.den from Nat.mul_div_cancel' la]
      _ = (g*i)*j := by ring
      _ = _ := by rw [show g*i = b.den from Nat.mul_div_cancel' lb]
  have z := (p.mul (scaleVal _ _ i0)).combine (q.mul (scaleVal _ _ j0)) dx dy d
  rw [mul_one,mul_one] at z
  exact z

theorem Represents.add (p : Represents x y a r) (q : Represents x y b s) :
    Represents x y (a+b) (r+s) := by
  change Represents x y (Bern.add a b) _
  apply (p.expand _ _).join (q.expand _ _)
  · simp only [Bern.expand]; omega
  · simp only [Bern.expand]; omega

theorem Represents.sub (p : Represents x y a r) (q : Represents x y b s) :
    Represents x y (a-b) (r-s) := p.add q.neg

theorem Represents.divRat (p : Represents x y a r) (v : ℚ) :
    Represents x y (a/v) (r/v) := by
  have t := p.mul (constValue x y (1/v))
  rw [Rat.cast_div,Rat.cast_one,one_div (v:ℝ),← div_eq_mul_inv] at t
  exact t

theorem lineValue (x y : ℝ) (u v : ℚ) : Represents x y (line u v) (lerp x u v) := by
  have p := (constValue x y u).add ((constValue x y (v-u)).mul (Xval x y))
  rw [Rat.cast_sub,show (u:ℝ)+(v-u:ℝ)*x = lerp x u v by unfold lerp; ring] at p
  exact p

theorem bandValue (x y : ℝ) (u v : ℚ) : Represents x y (band u v) (lerp y u v) := by
  have p := (constValue x y u).add ((constValue x y (v-u)).mul (Yval x y))
  rw [Rat.cast_sub,show (u:ℝ)+(v-u:ℝ)*y = lerp y u v by unfold lerp; ring] at p
  exact p

end
end Aloha.Bern
