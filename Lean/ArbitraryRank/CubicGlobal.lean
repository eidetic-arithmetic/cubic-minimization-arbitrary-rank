import CubicCut
import CubicDensity

/-! Extension from the lattice to the whole vector space. The shift q
annihilates the return polynomial. No choice of a basis of the zero flat or
of an algebraic generator of the lattice closure is required. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter Hyperreal
variable {ι κ : Type} {p : Model ι κ} {x v y z u d : Space ι} {s t a b : ℝ*}

theorem Huge.mul_std (ht : Huge t) (ha : Std a) (hp : 0 < a) : Huge (t * a) := by
  intro x hx
  exact (div_lt_iff₀ hp).mp (ht (show Lim (x/a) by rw [div_eq_mul_inv]; exact hx.mul ha.inv.lim))

theorem linear_nonneg (h : ∀ t : ℝ*, 0 ≤ a + t * b) : b = 0 := by
  by_contra hn
  have hh := h (-(a+1) / b)
  rw [div_mul_cancel₀ _ hn] at hh
  linarith

theorem linear_tail (h : ∀ t : ℝ*, s < t → 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra! hn
  let t := max (s+1) (-(a+1) / b)
  have hh := h t ((lt_add_one _).trans_le (le_max_left _ _))
  have hl := (div_le_iff_of_neg hn).mp (show -(a+1)/b ≤ t from le_max_right _ _)
  linarith only [hh,hl]

theorem quadratic_origin (h : ∀ t : ℝ*, 0 ≤ t ^ 2 * a + t * b) : 0 ≤ a ∧ b = 0 := by
  have ha : 0 ≤ a := by linarith only [h 1, h (-1)]
  refine ⟨ha, linear_nonneg (a := a) ?_⟩
  intro t
  by_cases ht : t = 0
  · simpa [ht]
  · have hh := mul_nonneg (sq_nonneg t) (h t⁻¹)
    rwa [show t^2 * (t⁻¹ ^ 2 * a + t⁻¹ * b) = a + t * b by field_simp] at hh

namespace Model

theorem Orth.g_sub (hv : p.Orth v d) (x : Space ι) (t : ℝ*) :
    p.g v (x - t • d) = p.g v x := by rw [sub_eq_add_neg, ← neg_smul, hv.g_move]

theorem g_shift (p : Model ι κ) (d x v : Space ι) (t : ℝ*) :
    p.g d (x + t • v) = p.g d x + t^2 * p.H d v + t * (6 * p.B d x v + p.J d v) := by
  rw [g, H_move, J_move, g]
  ring

theorem stationary (hp : ∀ v, 0 ≤ p.g d v) (hz : p.g d x = 0) (v : Space ι) :
    0 ≤ p.H d v ∧ p.g d (x + v) = p.H d v := by
  have he (t : ℝ*) : 0 ≤ t^2 * p.H d v + t * (6 * p.B d x v + p.J d v) := by
    simpa only [g_shift, hz, zero_add] using hp (x + t • v)
  obtain ⟨hh,hl⟩ := quadratic_origin he
  exact ⟨hh, by simpa [hz,hl] using p.g_shift d x v 1⟩

variable [Fintype ι] [Fintype κ]

theorem GridLower.lattice_sign (h : p.GridLower) (hi : p.IntegralWalls)
    (hd : StdV d) (hd' : p.Inner d) (hv : StdV v) (hv' : p.Dir v)
    (hvd : p.Orth d v) (hx : ZedV x) : 0 ≤ p.g v x := by
  obtain ⟨t,m,ht,-,hm,he⟩ := recurrence d
  have hu : NearV (x + (m - t • d)) x := by simpa using hx.std.near.add he
  have hk : p.K (x + m) := by
    intro j
    have hL := (p.realW j).eval hu
    rw [← add_sub_assoc, map_sub, map_smul, smul_eq_mul] at hL
    have hh := (ht.mul_std (p.realW j hd) (hd' j)).add hL.lim
    simpa only [add_sub_cancel] using hh.pos.le
  have h' := h.returns_star hi (hx.hint.add hm) hk hv hv'
  apply (p.nearg hv.near hu).nonneg
  rw [← add_sub_assoc, hvd.symm.g_sub]
  exact h'

theorem GridLower.global_sign (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (hv : StdV v) (hv' : p.Dir v)
    (hvd : p.Orth d v) : ∀ x, 0 ≤ p.g v x := by
  apply Kronecker.Test.global (q := y - z) _ (hy.shift hf.finite)
  refine ⟨fun _ _ hx => p.trackg hv.track hx, fun _ _ hx => p.nearg hv.near hx,
    (hf.agrees hv hv' hvd).symm.g_move, ?_⟩
  intro m hm
  obtain ⟨u,hu,hu'⟩ := hm.track
  exact (p.trackg hv.track hu).nonneg.mpr (Eventually.of_forall fun n =>
    h.lattice_sign hi hf.real hf.inside hv hv' hvd (hu' n))

end Model
#print axioms Model.GridLower.global_sign
end CubicMin
