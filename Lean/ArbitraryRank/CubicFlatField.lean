import CubicDerivation
import CubicRealRoots
import CubicRadical

/-! Every rational derivation preserves the singular flat W, then the
quadratic radical U inside W. This gives a linear differential proof
of algebraicity for a normalized extreme direction. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {x y d : Space ι} {a b : ℝ*}
namespace Delta
variable (δ : Delta)

def vec (x : Space ι) : Space ι := fun i => δ.val (x i)
theorem algV (h : ∀ δ : Delta, δ.vec x = 0) : AlgV x :=
  fun i => alg_of_algebraic <| algebraic fun δ => congrFun (h δ) i

theorem one : δ.val 1 = 0 := by
  have h := δ.product 1 1
  rw [one_mul,one_mul,mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem rational_mul (ha : RatVal a) (b : ℝ*) : δ.val (b*a) = δ.val b * a := by
  obtain ⟨r,rfl⟩ := ha
  rw [mul_comm b,mul_comm (δ.val b),← Rat.smul_def,← Rat.smul_def,map_rat_smul]

variable [Fintype ι]
theorem form {l : Form ι} (h : RatL l) (x : Space ι) :
    δ.val (l x) = l (δ.vec x) := by
  rw [Form.expand,map_sum,Form.expand]
  exact Finset.sum_congr rfl fun i _ => δ.rational_mul (h i) (x i)

theorem expand (B : Bilin ι) (x y : Space ι) :
    B x y = ∑ i, x i * B (unitV i) y := by
  conv_lhs => rw [← unitV_sum x]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem bilin {B : Bilin ι} (h : ∀ i, RatL (B (unitV i))) (x y : Space ι) :
    δ.val (B x y) = B (δ.vec x) y + B x (δ.vec y) := by
  rw [expand B x y,map_sum,expand B (δ.vec x),expand B x,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ.product,δ.form (h i),add_comm]
  rfl

end Delta

namespace Model
variable [Fintype ι] [Fintype κ] {p : Model ι κ} (δ : Delta)
omit [Fintype κ] in
theorem RationalData.diff {x y : Space ι} (hp : p.RationalData) (h : ∀ v, p.B x y v = 0) :
    ∀ v, p.B (δ.vec x) y v + p.B x (δ.vec y) v = 0 := by
  have ht (i : ι) : p.B (δ.vec x) y (unitV i) + p.B x (δ.vec y) (unitV i) = 0 := by
    rw [p.rot,p.rot y,p.rot x (δ.vec y),p.rot (δ.vec y)]
    have hb : ∀ j, RatL (p.B (unitV i) (unitV j)) := fun j k =>
      hp.1 (unitV_zed i).rat (unitV_zed j).rat (unitV_zed k).rat
    rw [← δ.bilin hb,p.rot,h,map_zero]
  intro v
  rw [Form.expand,Form.expand,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [← mul_add,ht,mul_zero]

omit [Fintype κ] in
theorem RationalData.diff_inner (hp : p.RationalData) (hd : p.Dir d) : δ.vec d ∈ p.W d := by
  apply mem_W.mpr
  intro v
  have h := hp.diff δ hd.2.1 v
  rw [p.swap (δ.vec d)] at h
  linarith only [h]

theorem RationalData.diff_W (hp : p.RationalData) (hs : p.Signs) (hi : p.Inner d)
    (hd : p.Dir d) (hx : x ∈ p.W d) : δ.vec x ∈ p.W d := by
  apply mem_W.mpr
  intro v
  have h := hp.diff δ (mem_W.mp hx) v
  rwa [hs.W_cross hi hd (hp.diff_inner δ hd) hx,zero_add] at h

theorem RationalData.diff_U (hp : p.RationalData) (hs : p.Signs) (hi : p.Inner d)
    (hd : p.Dir d) (hx : x ∈ p.U d) : δ.vec x ∈ p.U d := by
  obtain ⟨hw,ha⟩ := mem_U.mp hx
  refine mem_U.mpr ⟨hp.diff_W δ hs hi hd hw,fun v hv => ?_⟩
  have hb : ∀ j, RatL (p.A (unitV j)) := fun j k =>
    hp.2.1 (unitV_zed j).rat (unitV_zed k).rat
  have h := δ.bilin hb x v
  rw [ha v hv,map_zero,ha _ (hp.diff_W δ hs hi hd hv),add_zero] at h
  exact h.symm

end Model
#print axioms Model.RationalData.diff_U
end CubicMin
