import CubicExplicitAbsorb
import CubicExplicitIrregular

/-! Transfer the real absolute-value inequality to standard points of the logarithmic sign system. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)
variable {m H : ℕ} {M : Op (Fin m)} {R : PowerRow (Fin m)}
  {E : IntermediateField ℚ Galois.K} [NumberField E]


namespace Matched
variable (t : Matched E M R H)

theorem coe_a (i) : coeRingHom (reading E (t.x i none)) = |R.a i| := read_abs (t.fits i none)

theorem coe_exp (z : Fin m → ℤ) (b : ℕ) :
    coeRingHom (Real.exp (((b:ℝ)+1)⁻¹*size z)) =
      exponential (PowerSystem.margin b * gauge (zvec z)) := by
  rw [PowerSystem.margin,← size_gauge,← map_natCast coeRingHom b,← map_one coeRingHom,
    ← map_add,← map_inv₀,← map_mul]
  rfl

include t in
theorem lower (A : EffectiveSubspace.Statement) (h : Data E H) (ha : ∀ i, R.a i ≠ 0)
    (b : ℕ) (x : Space (Fin m)) (hx : ZedV x) (ho : ¬Box (exitBox H (card R.I) m b) x)
    (hr : R.Regular (M x)) : R.Lower (M x) (PowerSystem.margin b * gauge x) := by
  obtain ⟨z,rfl⟩ := hx.exact
  intro s i hi
  have ht := coe_le_coe.mpr (t.lower_real A h b ((t.regular z).mp hr) s hi
    (reading E) (size_outside ho))
  change coeRingHom _ ≤ coeRingHom _ at ht
  rw [map_mul,map_add,map_one,map_sum,read_abs (t.term_rel z i),map_mul,map_mul,t.coe_a,
    read_abs (t.sum_rel z s),coe_exp] at ht
  simp only [t.coe_a,PowerRow.term,abs_mul,abs_of_pos (exponential_pos _)] at ht
  rw [exponential_sub,← mul_div_assoc,div_le_iff₀ (exponential_pos _)]
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr (ha i))).mp
  unfold PowerRow.term
  convert ht using 1 <;> ring

include t in
theorem estimate (A : EffectiveSubspace.Statement) (h : Data E H) (ha : ∀ i, R.a i ≠ 0)
    {b v : ℕ} {D : Dialect} (hv : FullList D H (exceptions H (card R.I) m b) v) :
    Estimate D M R b (exitBox H (card R.I) m b) v :=
  ⟨t.lower A h ha b,t.irregular A h ha hv⟩

end Matched

#print axioms Matched.estimate
end CubicMin.Explicit
