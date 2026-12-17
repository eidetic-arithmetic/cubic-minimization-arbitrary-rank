import Mathlib

/-! Identities for the pure cubic order in its power basis. -/
namespace CubicNorm

def norm (a x y z : ℤ) : ℤ := x^3 + a*y^3 + a^2*z^3 - 3*a*x*y*z

theorem norm_mul (a x y z p q r : ℤ) :
    norm a (x*p + a*(y*r + z*q))
      (x*q + y*p + a*z*r) (x*r + y*q + z*p) =
    norm a x y z * norm a p q r := by
  unfold norm
  ring

theorem norm_unit : norm 2 1 1 1 = 1 := by norm_num [norm]

theorem norm_inverse_unit : norm 2 (-1) 1 0 = 1 := by norm_num [norm]

theorem translation_quadratic (a x y z u v w t : ℤ) :
    norm a (x+t*u) (y+t*v) (z+t*w) = norm a x y z +
      t*(3*x^2*u + 3*a*y^2*v + 3*a^2*z^2*w -
        3*a*(u*y*z + x*v*z + x*y*w)) +
      t^2*(3*x*u^2 + 3*a*y*v^2 + 3*a^2*z*w^2 -
        3*a*(u*v*z + u*y*w + x*v*w)) +
      t^3*norm a u v w := by
  unfold norm
  ring

end CubicNorm
