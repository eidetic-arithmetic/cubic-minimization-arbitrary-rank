import Squares.RiseCoefficients

/-! One expansion works also on the hyperplane where the denominator
vanishes. All PSD estimates remain on the entire free space. -/

namespace Squares.One.Search
open Polynomial Pencil Family
variable {I : Type} [Fintype I] {P : Pencil (I → ℚ)} {F : Sheet I}
  {x : ℤ} {e z p : I → ℚ}

def second (P : Pencil (I → ℚ)) (x : ℤ) (b : ℚ) (w : I → ℚ) :=
  b^2*P.b x + 2*b*P.l x w + P.base x w w

omit [Fintype I] in
theorem hom_along (hz : P.A z = 0) (hp : P.A p + P.base x z = P.r x)
    (w : I → ℚ) (b t : ℚ) :
    rawHom P 0 x t b (t • w - b • z) =
      series (first P b w) (second P x b w) (third P x b w z p) (b^2*P.adjC x z) t := by
  simp only [rawHom,series,first,second,third,adjQ,adjC,H,Pencil.price,scalar,
    ← hp,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,P.sa p z,P.sa w z,P.base_sym x w z,hz,LinearMap.zero_apply]
  ring

def factor (d : ℤ) (u : Option I → ℤ) : ℚ := ((d*u none:ℤ):ℚ)

def velocity (e : I → ℚ) (d : ℤ) (u : Option I → ℤ) : I → ℚ :=
  factor d u • e + (d:ℚ) • castGrid (fun i => u (some i))

omit [Fintype I] in
theorem travel (d t : ℤ) (u : Option I → ℤ) {Z : I → ℤ} (hZ : castGrid Z = (d:ℚ) • z) :
    factor d u • ((t:ℚ) • e) + castGrid (numerator d t Z u) =
      (t:ℚ) • velocity e d u - factor d u • z := by
  funext i
  have eq : (Z i : ℚ) = (d:ℚ)*z i := congrFun hZ i
  simp only [factor,velocity,castGrid,numerator,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
    smul_eq_mul,Int.cast_sub,Int.cast_mul,eq]
  ring

theorem mobile_along (g : P.Grid F 0 e) (hz : P.A z = 0)
    (hp : P.A p + P.base x z = P.r x) {d : ℤ} {Z : I → ℤ} (hZ : castGrid Z = (d:ℚ) • z)
    (u : Option I → ℤ) (t : ℤ) :
    let b := factor d u
    let w := velocity e d u
    (mobile F x d Z u t : ℚ) =
      2*series (first P b w) (second P x b w) (third P x b w z p) (b^2*P.adjC x z) t := by
  unfold mobile
  rw [polar_grid g]
  change 2*rawHom P 0 x t (factor d u) (factor d u • ((t:ℚ) • e) + _) = _
  rw [travel d t u hZ,hom_along hz hp]

variable [DecidableEq I]

theorem gap_ready (g : P.Grid F 0 e) (pos : Form.Nonneg P.A) (ha : 0 < P.a)
    (hz : P.A z = 0) (hp : P.A p + P.base x z = P.r x)
    {d : ℤ} {Z : I → ℤ} (hZ : castGrid Z = (d:ℚ) • z)
    {s : ℤ} (hs : 0 < (s:ℚ)) (small : P.Small x z p s)
    (hm : (reserve F x s:ℚ) ≤ P.a/2*(s:ℚ)^2) (u : Option I → ℤ) :
    Ready 0 (gap F x s d Z u) := by
  let b := factor d u
  let w := velocity e d u
  obtain ⟨hr,bound⟩ := powers pos ha small hm b w
  refine difference_ready (β := second P x b w) ?_ hs hr bound
  intro i
  unfold gap
  push_cast
  rw [mobile_along g hz hp hZ,mobile_along g hz hp hZ]
  simp only [Int.cast_add,b,w,factor,Int.cast_mul]
  ring

end Squares.One.Search
