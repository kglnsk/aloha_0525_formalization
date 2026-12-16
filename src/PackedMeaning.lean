import Packed
import Rates
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! A list of signed monomials is a semantic witness only. The kernel
calculation operates on the five scalar fields of Pack. -/
namespace Aloha.Bern
noncomputable section

structure Term where
  i : ℕ
  j : ℕ
  c : ℤ

def index (u : Term) := u.i+stride*u.j
def code (u : Term) := u.c*(radix:ℤ)^(index u)
def size (u : Term) := u.c.natAbs
def weight (x y : ℝ) (dx dy i j : ℕ) :=
  x^i*(1-x)^(dx-i)*y^j*(1-y)^(dy-j)
def value (x y : ℝ) (dx dy : ℕ) (u : Term) := u.c * weight x y dx dy u.i u.j
def inside (a : Pack) (u : Term) := u.i ≤ a.dx ∧ u.j ≤ a.dy

def Represents (x y : ℝ) (a : Pack) (r : ℝ) : Prop :=
  0 < a.den ∧ ∃ L : List Term,
  (∀ u ∈ L, inside a u) ∧ (L.map code).sum = a.z ∧ (L.map size).sum = a.mass ∧
  (L.map (value x y a.dx a.dy)).sum = (a.den:ℝ)*r

def times (u v : Term) : Term := ⟨u.i+v.i,u.j+v.j,u.c*v.c⟩
def product (l m : List Term) := l.flatMap (fun u => m.map (times u))

variable {a b : Pack} {x y r s : ℝ}

theorem inside_product {l m : List Term} (p : ∀ u ∈ l, inside a u)
    (q : ∀ v ∈ m, inside b v) : ∀ w ∈ product l m, inside (a*b) w := by
  intro w h
  obtain ⟨u,hu,t⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp t
  exact ⟨Nat.add_le_add (p u hu).1 (q v hv).1,Nat.add_le_add (p u hu).2 (q v hv).2⟩

theorem productSum {S : Type} [Semiring S] {l m : List Term} (f g h : Term → S)
    (p : ∀ u ∈ l, ∀ v ∈ m, f (times u v) = g u * h v) :
    ((product l m).map f).sum = (l.map g).sum * (m.map h).sum := by
  induction l with
  | nil => simp [product]
  | cons u us ih =>
    have e : (m.map (f ∘ times u)).sum = g u * (m.map h).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left (fun v hv => p u List.mem_cons_self v hv))
    simp only [product,List.flatMap_cons,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.sum_cons,add_mul,e]
    rw [← ih (fun w hw => p w (List.mem_cons_of_mem _ hw))]
    rfl

theorem mulCode (u v : Term) : code (times u v) = code u * code v := by
  have t : index (times u v) = index u + index v := by simp only [index,times]; ring
  unfold code
  rw [t,pow_add]
  unfold times
  ring

theorem mulValue (u v : Term) (p : inside a u) (q : inside b v) :
    value x y (a.dx+b.dx) (a.dy+b.dy) (times u v) =
      value x y a.dx a.dy u * value x y b.dx b.dy v := by
  unfold inside at *
  simp only [value,weight,times,Int.cast_mul,
    show a.dx+b.dx-(u.i+v.i) = a.dx-u.i+(b.dx-v.i) by omega,
    show a.dy+b.dy-(u.j+v.j) = a.dy-u.j+(b.dy-v.j) by omega,pow_add]
  ring

theorem Represents.mul (p : Represents x y a r) (q : Represents x y b s) :
    Represents x y (a*b) (r*s) := by
  obtain ⟨pd,l,pl,pc,pn,pv⟩ := p
  obtain ⟨qd,m,ql,qc,qn,qv⟩ := q
  refine ⟨Nat.mul_pos pd qd, product l m,inside_product pl ql,?_,?_,?_⟩
  · rw [productSum code code code (fun u _ v _ => mulCode u v),pc,qc]
    rfl
  · rw [productSum size size size (fun u _ v _ => Int.natAbs_mul u.c v.c),pn,qn]
    rfl
  · change ((product l m).map (value x y (a.dx+b.dx) (a.dy+b.dy))).sum =
      ((a.den*b.den:ℕ):ℝ)*(r*s)
    rw [productSum _ _ _ (fun u hu v hv => mulValue u v (pl u hu) (ql v hv)),pv,qv]
    push_cast
    ring

theorem Represents.pow (p : Represents x y a r) (k : ℕ) :
    Represents x y (a^k) (r^k) := by
  induction k with
  | zero =>
    change Represents x y (power a 0) _
    refine ⟨by simp [power],[⟨0,0,1⟩],?_,?_,?_,?_⟩ <;>
      simp [power,inside,code,index,size,value,weight]
  | succ k ih =>
    rw [pow_succ, show a^(k+1) = a^k * a by
      change power a (k+1) = Bern.mul (power a k) a
      simp only [Bern.mul,power,pow_succ,Nat.mul_succ]]
    exact ih.mul p

theorem constValue (x y : ℝ) (r : ℚ) : Represents x y (const r) (r:ℝ) := by
  refine ⟨r.den_pos,[⟨0,0,r.num⟩],?_,?_,?_,?_⟩
  · simp [inside,const]
  · simp [code,index,const]
  · simp [size,const]
  · simp [value,weight,const,Rat.cast_def]
    have := r.den_pos
    field_simp

theorem Xval (x y : ℝ) : Represents x y X x := by
  refine ⟨Nat.one_pos,[⟨1,0,1⟩],?_,?_,?_,?_⟩ <;> simp [X,inside,code,index,size,value,weight]

theorem Yval (x y : ℝ) : Represents x y Y y := by
  refine ⟨Nat.one_pos,[⟨0,1,1⟩],?_,?_,?_,?_⟩ <;> simp [Y,inside,code,index,size,value,weight]

theorem unityXval (x y : ℝ) : Represents x y unityX 1 := by
  refine ⟨Nat.one_pos,[⟨0,0,1⟩,⟨1,0,1⟩],?_,?_,?_,?_⟩ <;>
    simp [unityX,inside,code,index,size,value,weight]

theorem unityYval (x y : ℝ) : Represents x y unityY 1 := by
  refine ⟨Nat.one_pos,[⟨0,0,1⟩,⟨0,1,1⟩],?_,?_,?_,?_⟩ <;>
    simp [unityY,inside,code,index,size,value,weight]

end
end Aloha.Bern
