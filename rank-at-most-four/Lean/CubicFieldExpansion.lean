import CubicFieldNormChart
import Mathlib.Analysis.SpecificLimits.Normed

/-! A unit whose real embedding expands and whose chosen nonreal embedding
contracts. Normalized lattice columns then converge to the real axis. -/
namespace CubicFieldExpansion
open NumberField CubicFieldUnit TernaryUnitDescent IntegralUnitPeriod CubicFieldNormChart
open Filter Topology
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem expanding_unit (σ : K →+* ℝ) (τ : K →+* ℂ)
    (hd : InfinitePlace.mk τ≠InfinitePlace.mk (Complex.ofRealHom.comp σ)) :
    ∃ u : (𝓞 K)ˣ,1<σ (u:K) ∧ ‖τ (u:K)‖<1 ∧ Algebra.norm ℚ (u:K)=1 := by
  classical
  let w := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  obtain ⟨v,hv⟩ := Units.dirichletUnitTheorem.exists_unit K w
  have hx : 0<Real.log (w v) := by
    by_contra! hh
    have hle (i : InfinitePlace K) : (i.mult:ℝ)*Real.log (i v)≤0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      by_cases he : i=w
      · simpa [he] using hh
      · exact (hv i he).le
    have hs : (∑ i : InfinitePlace K,(i.mult:ℝ)*Real.log (i v))<0 :=
      Finset.sum_neg' (fun i _ => hle i)
        ⟨InfinitePlace.mk τ,Finset.mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos) (hv _ hd)⟩
    rw [Units.sum_mult_mul_log] at hs
    exact lt_irrefl _ hs
  have h₀ : τ (v:K)≠0 := (map_ne_zero τ).2 (NumberField.Units.coe_ne_zero v)
  have hτ : ‖τ (v:K)‖<1 := (Real.log_neg_iff (norm_pos_iff.mpr h₀)).1 (hv _ hd)
  change 0<Real.log ‖Complex.ofReal (σ (v:K))‖ at hx
  rw [Complex.norm_real,Real.norm_eq_abs] at hx
  have ha := (Real.log_pos_iff (abs_nonneg _)).1 hx
  refine ⟨v^2,?_,?_,?_⟩
  · rw [NumberField.Units.coe_pow,map_pow,← sq_abs]
    nlinarith only [ha,sq_nonneg (|σ (v:K)|-1)]
  · rw [NumberField.Units.coe_pow,map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hτ (by decide)
  · rw [NumberField.Units.coe_pow,map_pow]
    rcases (abs_eq (by norm_num : (0:ℚ)≤1)).1 (NumberField.Units.norm K v) with he|he <;> rw [he] <;> norm_num

theorem on_lattice (σ : K →+* ℝ) (τ : K →+* ℂ)
    (hd : InfinitePlace.mk τ≠InfinitePlace.mk (Complex.ofRealHom.comp σ))
    (e : Basis (Fin 3) ℤ (𝓞 K)) (A : Mat 3) (hA : A.det≠0) :
    ∃ (u : (𝓞 K)ˣ) (J : Mat 3),1<σ (u:K) ∧ ‖τ (u:K)‖<1 ∧ Algebra.norm ℚ (u:K)=1 ∧
       (unitMatrix e u:Mat 3)=1+A.det • J := by
  obtain ⟨v,hr,hc,hn⟩ := expanding_unit σ τ hd
  obtain ⟨m,hm,J,hM⟩ := CubicLatticeConjugation.principal_power (unitMatrix e v) A.det hA
  refine ⟨v^m,J,?_,?_,?_,?_⟩
  · rw [NumberField.Units.coe_pow,map_pow]; exact one_lt_pow₀ hr (Nat.ne_of_gt hm)
  · rw [NumberField.Units.coe_pow,map_pow,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hc (Nat.ne_of_gt hm)
  · rw [NumberField.Units.coe_pow,map_pow,hn,one_pow]
  · have hh : unitMatrix e (v^m)=(unitMatrix e v)^m := map_pow (Units.map (Algebra.leftMulMatrix e).toMonoidHom) v m
    rw [hh,Units.val_pow_eq_pow_val]; exact hM

theorem obs_add {F : Type*} [Field F] [Algebra ℝ F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (x y : Fin 3 → ℝ) : obs e φ (x+y)=obs e φ x+obs e φ y := by
  simp only [obs,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

noncomputable def observations (e : Basis (Fin 3) ℤ (𝓞 K)) (σ : K →+* ℝ) (τ : K →+* ℂ) (A : Mat 3) :
    (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ where
  toFun x := (obs e σ (realImage A x),obs e τ (realImage A x))
  map_add' x y := by
    have h : realImage A (x+y)=realImage A x+realImage A y := by ext; simp [realImage,mul_add,Finset.sum_add_distrib]
    exact Prod.ext (by simp only [h,obs_add,Prod.fst_add]) (by simp only [h,obs_add,Prod.snd_add])
  map_smul' a x := by
    apply Prod.ext
    · simp [real_smul,obs_smul]
    · simp [real_smul,obs_smul,Complex.real_smul]

theorem power_action (M : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ) (B : Mat 3) (a : ℝ) (t : ℂ)
    (h : ∀ x,M (realImage B x)=(a*(M x).1,t*(M x).2)) (v : Fin 3 → ℝ) (n : ℕ) :
    M (realImage (B^n) v)=(a^n*(M v).1,t^n*(M v).2) := by
  induction n with
  | zero =>
    have hI : realImage (1 : Mat 3) v=v := by
      change ((Int.castRingHom ℝ).mapMatrix (1:Mat 3)).mulVec v=v; rw [map_one,Matrix.one_mulVec]
    simp [hI]
  | succ n ih => rw [pow_succ',CubicLatticeConjugation.real_mult,h,ih]; simp only [pow_succ']; apply Prod.ext <;> simp <;> ring

theorem projective_limit (M : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ) (hM : Function.Injective M)
    (v d : Fin 3 → ℝ) (a : ℝ) (t : ℂ) (B : Mat 3) (hr : 1<a) (hc : ‖t‖<1)
    (h : ∀ x,M (realImage B x)=(a*(M x).1,t*(M x).2))
    (hs : 0<(M d).1) (hz : (M d).2=0) :
    Tendsto (fun n : ℕ => (a⁻¹)^n • realImage (B^n) v) atTop (𝓝 (((M v).1/(M d).1) • d)) := by
  let E := LinearMap.isClosedEmbedding_of_injective (f:=M) (LinearMap.ker_eq_bot.mpr hM)
  apply E.tendsto_nhds_iff.mpr
  have hp := power_action M B a t h v
  have hlt : ‖(a⁻¹:ℂ)*t‖<1 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a)]
    exact mul_lt_one_of_nonneg_of_lt_one_left (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hr) hc.le
  have target : M (((M v).1/(M d).1) • d)=((M v).1,0) := by
    rw [map_smul]; apply Prod.ext
    · change _*(M d).1=(M v).1; field_simp
    · simp [hz,Complex.real_smul]
  have point (n : ℕ) : M ((a⁻¹)^n • realImage (B^n) v)=((M v).1,(((a:ℂ)⁻¹*t)^n)*(M v).2) := by
    rw [map_smul,hp]; apply Prod.ext
    · change (a⁻¹)^n*(a^n*(M v).1)=(M v).1; rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (by linarith),one_pow,one_mul]
    · change Complex.ofReal ((a⁻¹)^n)*(t^n*(M v).2)=_
      rw [Complex.ofReal_pow,Complex.ofReal_inv,mul_pow,mul_assoc]
  rw [target]
  simp only [Function.comp_def,point]
  apply tendsto_const_nhds.prodMk_nhds
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const ((M v).2)

end CubicFieldExpansion
