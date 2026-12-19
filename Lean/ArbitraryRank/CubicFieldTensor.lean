import CubicScalarParts
import CubicAxis

/-! The marked tensor over the algebraic numbers. The finite basis
identities in this file give the scalar extension and its equivariance. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type} [Fintype ι] {f : Marked ι} {v w z : V ι}
  {x y t : Space ι}

theorem expand (B : Cub ι) (v w z) :
    B v w z = ∑ k, ∑ j, ∑ i, z k * (w j * (v i * B (e i) (e j) (e k))) := by
  conv_lhs => rw [← e_sum v,← e_sum w,← e_sum z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]

theorem pull_expand (B : Cub ι) (P Q R : M ι) (v w z) :
    B (P v) (Q w) (R z) =
    ∑ k, ∑ j, ∑ i, z k * (w j * (v i * B (P (e i)) (Q (e j)) (R (e k)))) := by
  conv_lhs => rw [← e_sum v,← e_sum w,← e_sum z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]

structure Tensor (ι : Type) where
  time : Dual ι
  B : Cub ι
  swap : ∀ v w z, B v w z = B w v z
  swap' : ∀ v w z, B v w z = B v z w
  equiv : ∀ (g : G) v, time (act g v) = g (time v)
  stable : ∀ (g : G) v w z, B (act g v) (act g w) (act g z) = g (B v w z)

structure Extension (f : Marked ι) (F : Tensor ι) : Prop where
  time : ∀ ⦃x v⦄, Link x v → Rel (f.time x) (F.time v)
  form : ∀ ⦃x y t v w z⦄, Link x v → Link y w → Link t z → Rel (f.B x y t) (F.B v w z)

namespace Extension
variable {F : Tensor ι}

theorem of_units (ht : ∀ i, Rel (f.time (unitV i)) (F.time (e i)))
    (hb : ∀ i j k, Rel (f.B (unitV i) (unitV j) (unitV k)) (F.B (e i) (e j) (e k))) :
    Extension f F := by
  constructor
  · intro x v hx
    rw [Form.expand,← e_sum v,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact Corresponds.sum fun i _ => (hx i).mul (ht i)
  · intro x y t v w z hx hy ht'
    rw [Trilin.expand,expand]
    exact Corresponds.sum fun k _ => Corresponds.sum fun j _ => Corresponds.sum fun i _ =>
      (ht' k).mul ((hy j).mul ((hx i).mul (hb i j k)))

open scoped Classical in
def num (x : ℝ*) : K := if h : RatVal x then ((Classical.choose h : ℚ) : K) else 0

theorem num_rel {a : ℝ*} (ha : RatVal a) : Rel a (num a) := by
  simp only [num,dite_eq_left ha]
  have h : ∃ r : ℚ, a = r := ha
  exact (congrArg (fun x : ℝ* => Rel x (h.choose : K)) h.choose_spec).mpr (Corresponds.rat h.choose)

theorem num_fixed (a : ℝ*) (g : G) : g (num a) = num a := by
  unfold num;split
  · exact map_ratCast _ _
  · exact map_zero _

def clock (f : Marked ι) : Dual ι :=
  ∑ i, num (f.time (unitV i)) • (LinearMap.proj i : Dual ι)

def formK (f : Marked ι) : Cub ι :=
  ∑ i, (LinearMap.proj i : Dual ι).smulRight
    (∑ j, (LinearMap.proj j : Dual ι).smulRight
      (∑ k, num (f.B (unitV i) (unitV j) (unitV k)) • (LinearMap.proj k : Dual ι)))

theorem clock_e (f : Marked ι) (i) : clock f (e i) = num (f.time (unitV i)) := by
  classical
  simp [clock,LinearMap.sum_apply,e]

theorem formK_e (f : Marked ι) (i j k) :
    formK f (e i) (e j) (e k) = num (f.B (unitV i) (unitV j) (unitV k)) := by
  classical
  simp [formK,LinearMap.sum_apply,e,ite_smul]

def tensor (f : Marked ι) : Tensor ι where
  time := clock f
  B := formK f
  swap v w z := by
    rw [expand,expand (formK f) w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [formK_e,formK_e,f.swap]; ring
  swap' v w z := by
    rw [expand,expand (formK f) v z,Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [formK_e,formK_e,f.swap']; ring
  equiv g v := by simp only [clock,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,act_apply,map_sum,map_mul,num_fixed]
  stable g v w z := by
    rw [expand,expand (formK f) v]
    simp only [act_apply,formK_e,map_sum,map_mul,num_fixed]

theorem lift (h : f.Rational) : Extension f (tensor f) := by
  apply of_units
  · intro i;change Rel _ (clock f (e i))
    rw [clock_e];exact num_rel (h.1 i)
  · intro i j k;change Rel _ (formK f (e i) (e j) (e k))
    rw [formK_e];exact num_rel (h.2 i j k)

end Extension
#print axioms Extension.lift
end CubicMin.Galois
