import Squares.AxesTwo

/-! Rational projection onto the two directions and the height.
The complementary linear readings keep track of all remaining coordinates. -/
noncomputable section
namespace Squares.One.Guard.Axes

variable {I : Type} {Q : Guard I} {o : I → ℤ} (E : Axes Q o)

def a := Q.A E.u E.u
def b := Q.A E.v E.v
def X : Price (I → ℚ) := E.a⁻¹ • Q.A E.u
def M : Price (I → ℚ) := E.b⁻¹ • Q.A E.v

def chart (x m t : ℚ) := x • E.u + m • E.v + t • E.k

def rest : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
  LinearMap.id - (E.X.smulRight E.u + E.M.smulRight E.v + (Q.height o).smulRight E.k)

theorem rest_eq (z) : E.rest z = z - E.chart (E.X z) (E.M z) (Q.height o z) := rfl

theorem chart_X (x m t : ℚ) : E.X (E.chart x m t) = x := by
  simp only [X,chart,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,E.orth,
    Q.sym E.u E.k,E.null,LinearMap.zero_apply,mul_zero,add_zero,a]
  rw [inv_mul_cancel₀ E.up.ne',mul_one]

theorem chart_M (x m t : ℚ) : E.M (E.chart x m t) = m := by
  simp only [M,chart,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,Q.sym E.v E.u,E.orth,
    Q.sym E.v E.k,E.null,LinearMap.zero_apply,mul_zero,zero_add,add_zero,b]
  rw [inv_mul_cancel₀ E.vp.ne',mul_one]

theorem chart_H (x m t : ℚ) : Q.height o (E.chart x m t) = t := by
  simp [chart,E.hu,E.hv,E.hk]

theorem chart_rest (x m t : ℚ) : E.rest (E.chart x m t) = 0 := by
  rw [rest_eq,chart_X,chart_M,chart_H,sub_self]

theorem chart_val (x m t : ℚ) :
    Q.A (E.chart x m t) (E.chart x m t) = E.a*x^2 + E.b*m^2 := by
  simp only [chart,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Q.sym E.v E.u,E.orth,Q.sym E.u E.k,Q.sym E.v E.k,E.null,LinearMap.zero_apply,a,b]
  ring

theorem bound (z) : E.a*(E.X z)^2 + E.b*(E.M z)^2 ≤ Q.A z z := by
  have ex : Q.A E.u z = E.a*E.X z := by
    simp only [X,a,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ E.up.ne',one_mul]
  have em : Q.A E.v z = E.b*E.M z := by
    simp only [M,b,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ E.vp.ne',one_mul]
  let w := E.chart (E.X z) (E.M z) 0
  have h : Q.A w z = E.a*(E.X z)^2 + E.b*(E.M z)^2 := by
    simp only [w,chart,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ex,em]
    ring
  have p := Q.psd (z-w)
  simp only [map_sub,LinearMap.sub_apply,Q.sym z w,h] at p
  have e : Q.A w w = _ := E.chart_val (E.X z) (E.M z) 0
  linarith only [e,p]

theorem recover {z y} (hx : E.X z = E.X y) (hm : E.M z = E.M y)
    (ht : Q.height o z = Q.height o y) (hr : E.rest z = E.rest y) : z = y := by
  rw [rest_eq,rest_eq,hx,hm,ht] at hr
  exact sub_left_inj.mp hr

theorem feasible (x m : ℚ) :
    Q.val (castGrid o + E.chart x m (E.a*x^2+E.b*m^2)) = Q.val (castGrid o) := by
  rw [difference,chart_val,chart_H,add_sub_cancel_right]

end Squares.One.Guard.Axes
