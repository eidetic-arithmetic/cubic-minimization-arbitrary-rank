import IntegralUnitPeriod
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Dirichlet's unit theorem supplies a positive norm-one contraction at any
real embedding of a cubic field. A positive power preserves the specified
lattice coset in every integral basis. -/
namespace CubicFieldUnit
open NumberField Matrix IntegralUnitPeriod
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem contracting_unit (σ : K →+* ℝ) (hdeg : 3≤Module.finrank ℚ K) :
    ∃ u : (𝓞 K)ˣ, 0<σ (u:K) ∧ σ (u:K)<1 ∧ Algebra.norm ℚ (u:K)=1 := by
  classical
  let w := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have hcard : 1<Fintype.card (InfinitePlace K) := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  letI : Nontrivial (InfinitePlace K) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨v,hv⟩ := exists_ne w
  obtain ⟨u,hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  have hz : σ (u:K)≠0 := (map_ne_zero σ).2 (NumberField.Units.coe_ne_zero u)
  have hlog := hu w hv.symm
  change Real.log ‖Complex.ofReal (σ (u:K))‖<0 at hlog
  rw [Complex.norm_real,Real.norm_eq_abs] at hlog
  have ha := (Real.log_neg_iff (abs_pos.mpr hz)).1 hlog
  have hab := abs_lt.mp ha
  refine ⟨u^2,?_,?_,?_⟩
  · rw [NumberField.Units.coe_pow,map_pow]; exact sq_pos_of_ne_zero hz
  · rw [NumberField.Units.coe_pow,map_pow]; nlinarith [mul_pos (by linarith only [hab.1] : 0<1+σ (u:K)) (by linarith only [hab.2] : 0<1-σ (u:K))]
  · rw [NumberField.Units.coe_pow,map_pow]
    have h := NumberField.Units.norm K u
    rcases (abs_eq (by norm_num : (0:ℚ)≤1)).1 h with he|he <;> rw [he] <;> norm_num

noncomputable def unitMatrix (e : Basis (Fin 3) ℤ (𝓞 K)) (u : (𝓞 K)ˣ) : (Mat 3)ˣ :=
  Units.map (Algebra.leftMulMatrix e).toMonoidHom u

theorem matrix_mul (e : Basis (Fin 3) ℤ (𝓞 K)) (u : (𝓞 K)ˣ) (z : 𝓞 K) :
    (unitMatrix e u : Mat 3).mulVec (e.equivFun z)=e.equivFun ((u:𝓞 K)*z) :=
  Algebra.leftMulMatrix_mulVec_repr e _ _

theorem coset_contraction (σ : K →+* ℝ) (hdeg : Module.finrank ℚ K=3)
    (e : Basis (Fin 3) ℤ (𝓞 K)) (D : ℕ) (hD : 0<D) (c : Vec 3) :
    ∃ u : (𝓞 K)ˣ, 0<σ (u:K) ∧ σ (u:K)<1 ∧ Algebra.norm ℚ (u:K)=1 ∧
      (∀ i,(D:ℤ) ∣ (unitMatrix e u : Mat 3).mulVec c i-c i) := by
  obtain ⟨u,hpos,hlt,hn⟩ := contracting_unit σ hdeg.ge
  let U := unitMatrix e u
  let m := period U D hD c
  obtain ⟨hm,hh⟩ := period_spec U D hD c
  refine ⟨u^m,?_,?_,?_,?_⟩
  · rw [NumberField.Units.coe_pow,map_pow]; exact pow_pos hpos _
  · rw [NumberField.Units.coe_pow,map_pow]; exact pow_lt_one₀ hpos.le hlt (Nat.ne_of_gt hm)
  · rw [NumberField.Units.coe_pow,map_pow,hn,one_pow]
  · have he : unitMatrix e (u^m)=(unitMatrix e u)^m := map_pow (Units.map (Algebra.leftMulMatrix e).toMonoidHom) u m
    rw [he,Units.val_pow_eq_pow_val]; exact hh



theorem coordinate_action (e : Basis (Fin 3) ℤ (𝓞 K)) (u : (𝓞 K)ˣ) (x : Vec 3) :
    e.equivFun.symm ((unitMatrix e u : Mat 3).mulVec x)=(u:𝓞 K)*e.equivFun.symm x := by
  apply e.equivFun.injective
  simpa only [LinearEquiv.apply_symm_apply] using matrix_mul e u (e.equivFun.symm x)

theorem norm_invariant (e : Basis (Fin 3) ℤ (𝓞 K)) (u : (𝓞 K)ˣ) (hu : Algebra.norm ℚ (u:K)=1)
    (x : Vec 3) : Algebra.norm ℚ ((e.equivFun.symm ((unitMatrix e u : Mat 3).mulVec x):𝓞 K):K)=
      Algebra.norm ℚ ((e.equivFun.symm x:𝓞 K):K) := by
  rw [coordinate_action]
  change Algebra.norm ℚ ((u:K)*((e.equivFun.symm x:𝓞 K):K))=_
  rw [map_mul,hu,one_mul]

end CubicFieldUnit
