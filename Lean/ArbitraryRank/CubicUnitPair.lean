import CubicUnitBasis
import CubicPeakedUnit

/-! Turn an equivariant norm-one array and its inverse into a pair of
integral transformations. Squaring guarantees positivity of every
distinguished real scalar. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι β : Type} {f : Marked ι} {F : Tensor ι} {L : Layout ι β} {c : Cover f β}
  {z w : Scalars β} {a : K} {n : ℤ} {g h : Op ι}

theorem Layout.NormOne.squared (hz : L.NormOne z) : L.NormOne (z*z) := by
  refine ⟨?_,fun i => ?_⟩
  · intro g i j k l hp hs
    simp only [Pi.mul_apply,map_mul,hz.equiv g _ _ _ _ hp hs]
  · simp only [Pi.mul_apply]
    calc
      _ = (z i 0 * z i 1 * z i 2) * (z i 0 * z i 1 * z i 2) := by ring
      _ = 1 := by rw [hz.prod,one_mul]

theorem Layout.NormOne.real (hz : L.NormOne z) (i) : cc (z i 0) = z i 0 :=
  hz.equiv cc _ _ _ _ (L.fixed i) ((L.real i 0).mpr rfl)

theorem square_rel (hr : cc a = a) (ha : a ≠ 0) :
    Rel ↑(Real.exp (lg a + lg a)) (a*a) := by
  obtain ⟨x,hx⟩ := exists_left hr
  obtain ⟨r,h1,h2⟩ := hx
  have he : ‖embed a‖ = |r| := by rw [← h2];exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  have hn := norm_pos_iff.mpr ((map_ne_zero embed).mpr ha)
  rw [Real.exp_add,lg,Real.exp_log hn,he,← sq,sq_abs,sq,Hyperreal.coe_mul]
  exact Corresponds.mul (x := realH r) (y := realH r) ⟨r,rfl,h2⟩ ⟨r,rfl,h2⟩

def logSq (z : Scalars β) : β → ℝ := fun k => lg (z k 0) + lg (z k 0)

theorem logSq_inv (he : ∀ k j, w k j = (z k j)⁻¹) : logSq w = -logSq z := by
  funext k
  simp only [logSq,he,lg,map_inv₀,norm_inv,Real.log_inv,Pi.neg_apply,neg_add]

namespace Assigned
variable [Fintype ι] [Fintype β] (b : Assigned L F c)
include b

theorem cancel (he : ∀ i j, w i j * z i j = 1) (v) :
    L.scale w (L.scale z v) = v := by
  rw [← L.all v,map_add,map_add,b.fixed_left,b.fixed_left,map_sum,map_sum]
  apply congrArg (L.rest v + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← L.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.apply_left,map_smul,b.apply_left,smul_smul,mul_comm,he,one_smul]

theorem cancel_real (hg : Bridge g (L.scale z)) (hh : Bridge h (L.scale w))
    (he : ∀ i j, w i j * z i j = 1) (x) : h (g x) = x := by
  have hid : Bridge (LinearMap.id : Op ι) LinearMap.id := fun _ _ h => h
  exact DFunLike.congr_fun (((hh.comp hg).iff hid).mpr (LinearMap.ext (b.cancel he))) x

theorem step (hc : L.Clears n) (hz : L.NormOne z) (hn : ∀ i j, z i j ≠ 0)
    (h : ∀ i j, Congruent n (z i j)) :
    ∃ g, Bridge g (L.scale (z*z)) ∧ c.Step (logSq z) g := by
  have ht (i) : Rel (expV (logSq z) i) ((z*z) i 0) := square_rel (hz.real i) (hn i 0)
  obtain ⟨g,hg,-⟩ := hz.squared.equiv.rational
  exact ⟨g,hg,hc.lattice hz.squared.equiv (fun i j => (h i j).mul (h i j)) hg,
    fun i => (ht i).alg,b.action hz.squared hg ht (expV_pos _)⟩

theorem pair (hc : L.Clears n) (hz : L.NormOne z) (hw : L.NormOne w)
    (hn : ∀ i j, z i j ≠ 0) (he : ∀ i j, w i j = (z i j)⁻¹)
    (h : ∀ i j, Congruent n (z i j)) (h' : ∀ i j, Congruent n (w i j)) :
    ∃ g j, c.Pair (logSq z) g j := by
  obtain ⟨g,hg,ha⟩ := b.step hc hz hn h
  obtain ⟨j,hj,hb⟩ := b.step hc hw (fun i j => by rw [he];exact inv_ne_zero (hn i j)) h'
  rw [logSq_inv he] at hb
  have hp (i k) : (w*w) i k * (z*z) i k = 1 := by
    simp only [Pi.mul_apply,he,← mul_inv_rev]
    exact inv_mul_cancel₀ (mul_ne_zero (hn i k) (hn i k))
  exact ⟨g,j,ha,hb,b.cancel_real hg hj hp,
    b.cancel_real hj hg (fun i k => (mul_comm ..).trans (hp i k))⟩

end Assigned
#print axioms Assigned.pair
end CubicMin.Galois
