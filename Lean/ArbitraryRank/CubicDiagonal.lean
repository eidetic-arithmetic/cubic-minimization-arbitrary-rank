import CubicTriangular

/-! The lifted operator is split semisimple. The spectral projections
are explicit quadratic polynomials. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Split
variable {ι : Type} {d : Split ι} {D : Op ι} {x : Space ι}

def plus (D : Op ι) : Op ι := (1/6 : ℝ*) • (D.comp D + D)
def minus (D : Op ι) : Op ι := (1/3 : ℝ*) • (D.comp D - (2 : ℝ*) • D)

theorem plus_apply (D : Op ι) (x : Space ι) :
    plus D x = (1/6 : ℝ*) • (D (D x) + D x) := rfl
theorem minus_apply (D : Op ι) (x : Space ι) :
    minus D x = (1/3 : ℝ*) • (D (D x) - (2 : ℝ*) • D x) := rfl

theorem plus_high (hx : D x = (2 : ℝ*) • x) : plus D x = x := by
  rw [plus_apply,hx,map_smul,hx]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem minus_high (hx : D x = (2 : ℝ*) • x) : minus D x = 0 := by
  rw [minus_apply,hx,map_smul,hx,sub_self,smul_zero]

theorem plus_low (hx : D x = -x) : plus D x = 0 := by
  rw [plus_apply,hx,map_neg,hx,neg_add_cancel,smul_zero]
theorem minus_low (hx : D x = -x) : minus D x = x := by
  rw [minus_apply,hx,map_neg,hx]
  funext i
  simp only [Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
  ring

namespace Triangular

theorem kernel (h : d.Triangular D) (hx : d.Y x = 0) : d.A (D x) = D x := by
  have hn := h.middle x
  rw [N_apply d x,hx,sub_zero,map_sub,h.high,map_sub,map_smul,NA,smul_zero,sub_zero] at hn
  have hy := h.low x
  rw [hx,neg_zero] at hy
  rw [N_apply,hy,sub_zero,sub_eq_zero] at hn
  exact hn.symm

theorem double (h : d.Triangular D) (hx : d.Y x = 0) :
    D (D x) = (2 : ℝ*) • D x := by
  simpa only [h.kernel hx] using h.high (D x)

theorem plus_image (h : d.Triangular D) (x : Space ι) : d.A (plus D x) = plus D x := by
  have hy : d.Y (D x + x) = 0 := by rw [map_add,h.low,neg_add_cancel]
  rw [plus_apply,map_smul,← map_add,h.kernel hy]

theorem plus_eigen (h : d.Triangular D) (x : Space ι) :
    D (plus D x) = (2 : ℝ*) • plus D x := by
  simpa only [h.plus_image] using h.high (plus D x)

theorem minus_eigen (h : d.Triangular D) (x : Space ι) :
    D (minus D x) = - minus D x := by
  have hy : d.Y (D x + x) = 0 := by rw [map_add,h.low,neg_add_cancel]
  have he := h.double hy
  rw [map_add,map_add] at he
  rw [minus_apply,map_smul,map_sub,map_smul]
  funext i
  have h' := congrFun he i
  simp only [Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul] at h' ⊢
  linarith only [h']

theorem minus_proj (h : d.Triangular D) (x : Space ι) : d.Y (minus D x) = d.Y x := by
  rw [minus_apply,map_smul,map_sub,map_smul,h.low,h.low]
  funext i
  simp only [Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem minus_ker (h : d.Triangular D) (hx : d.Y x = 0) : minus D x = 0 := by
  rw [minus_apply,h.double hx,sub_self,smul_zero]

def split (h : d.Triangular D) : Split ι where
  A := plus D
  Y := minus D
  AA x := plus_high (h.plus_eigen x)
  YY x := minus_low (h.minus_eigen x)
  AY x := plus_low (h.minus_eigen x)
  YA x := minus_high (h.plus_eigen x)

theorem same_A (h : d.Triangular D) (x : Space ι) : d.A (h.split.A x) = h.split.A x :=
  h.plus_image x
theorem fix_A (h : d.Triangular D) (x : Space ι) : h.split.A (d.A x) = d.A x :=
  plus_high (h.high x)
theorem same_Y (h : d.Triangular D) (x : Space ι) : d.Y (h.split.Y x) = d.Y x :=
  h.minus_proj x
theorem fix_Y (h : d.Triangular D) (x : Space ι) : h.split.Y (d.Y x) = h.split.Y x := by
  have he := h.minus_ker (show d.Y (d.Y x - x) = 0 by simp)
  rw [map_sub,sub_eq_zero] at he
  exact he

theorem split_real (h : d.Triangular D) (hd : StdMap D) : h.split.Real := by
  have h2 := Std.ofNat 2
  exact ⟨((hd.comp hd).add hd).smul (Std.one.div (Std.ofNat 6)),
    ((hd.comp hd).sub (hd.smul h2)).smul (Std.one.div (Std.ofNat 3))⟩

theorem split_E (h : d.Triangular D) : h.split.E = D := by
  apply LinearMap.ext; intro x
  change (2 : ℝ*) • plus D x - minus D x = D x
  rw [plus_apply,minus_apply]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

end Triangular
#print axioms Triangular.split_E
end CubicMin.Split
