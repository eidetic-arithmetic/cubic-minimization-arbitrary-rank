import CubicQuaternaryContactField
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Analysis.Polynomial.CauchyBound
namespace CubicIntegralCoordinates
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem transfer (F : ℤ[X]) (a : K) (ι : K →+* ℝ) (h : (F.map (Int.castRingHom ℝ)).IsRoot (ι a)) :
    aeval a F=0 := by
  apply ι.injective; rw [map_zero,aeval_def,hom_eval₂]
  rw [show ι.comp (algebraMap ℤ K)=Int.castRingHom ℝ from Subsingleton.elim ..]
  exact (eval_map ..).symm.trans h

theorem integral (F : ℤ[X]) (ne : F≠0) (x : K) (root : aeval x F=0) : IsIntegral ℤ ((F.leadingCoeff:K)*x) :=
  ⟨F.integralNormalization,F.monic_integralNormalization ne,
    integralNormalization_aeval_eq_zero root (fun t h => by change (t:K)=0 at h; exact_mod_cast h)⟩

omit [CharZero K] in
theorem conjugate_bound (F : ℤ[X]) (ne : F≠0) (B : ℕ) (m : ∀ i,|F.coeff i|≤(2:ℤ)^B)
    (x : K) (root : aeval x F=0) (φ : K →+* ℂ) : ‖φ x‖≤(2:ℝ)^B+1 := by
  let G := F.map (Int.castRingHom ℂ)
  have nz : G≠0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α:=ℂ))).mpr ne
  have rt : G.IsRoot (φ x) := by
    have h := congrArg φ root
    rw [map_zero,aeval_def,hom_eval₂,show φ.comp (algebraMap ℤ K)=Int.castRingHom ℂ from Subsingleton.elim ..] at h
    exact (eval_map ..).trans h
  have b (i) : ‖G.coeff i‖₊≤(2:NNReal)^B := by
    rw [←NNReal.coe_le_coe]; simp only [NNReal.coe_pow,NNReal.coe_ofNat,coe_nnnorm,G,coeff_map,Int.coe_castRingHom,Complex.norm_intCast]
    exact_mod_cast m i
  have sup := Finset.sup_le (s:=Finset.range G.natDegree) (fun i _ => b i)
  have lc : (1:NNReal)≤‖G.leadingCoeff‖₊ := by
    rw [←NNReal.coe_le_coe]; simp only [G,leadingCoeff_map' (f:=Int.castRingHom ℂ) (Int.cast_injective (α:=ℂ)),coe_nnnorm,Int.coe_castRingHom,Complex.norm_intCast,NNReal.coe_one]
    exact_mod_cast (show (1:ℤ)≤|F.leadingCoeff| by have h := abs_pos.mpr (leadingCoeff_ne_zero.mpr ne); omega)
  have gap : G.cauchyBound≤(2:NNReal)^B+1 := by
    unfold cauchyBound
    exact add_le_add_right ((div_le_self (by positivity) lc).trans sup) _
  exact_mod_cast (rt.norm_lt_cauchyBound nz).le.trans gap

/-- A common denominator for coordinates in a number field, with simultaneous
bounds at every complex embedding. The annihilators may have arbitrary degrees. -/
theorem common {n : ℕ} (x : Fin n → K) (ι : K →+* ℝ) (B : ℕ)
    (roots : ∀ i,∃ F : ℤ[X],F≠0 ∧ (∀ j,|F.coeff j|≤(2:ℤ)^B) ∧ (F.map (Int.castRingHom ℝ)).IsRoot (ι (x i))) :
    ∃ D : ℤ,D≠0 ∧ |D|≤(2:ℤ)^(B*n) ∧
      (∀ i,IsIntegral ℤ ((D:K)*x i)) ∧
      ∀ (φ : K →+* ℂ) i,‖φ ((D:K)*x i)‖≤(2:ℝ)^(B*(n+1)+1) := by
  classical
  choose F ne height rt using roots
  let d := fun i => (F i).leadingCoeff
  let D := ∏ i,d i
  have den (i) := transfer (F i) (x i) ι (rt i)
  have bound : |D|≤(2:ℤ)^(B*n) := by
    rw [show D=∏ i,d i from rfl,Finset.abs_prod,pow_mul]
    simpa using Finset.prod_le_prod (s:=Finset.univ) (fun i _ => abs_nonneg (d i)) (fun i _ => height i (F i).natDegree)
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (ne i)),bound,fun i => ?_,fun φ i => ?_⟩
  · obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have e : (D:K)*x i=(c:K)*((d i:K)*x i) := by change (↑(∏ j,d j):K)*_= _; rw [hc,Int.cast_mul]; ring
    exact e ▸ (isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=c)).mul (integral (F i) (ne i) (x i) (den i))
  · have z : ‖φ (D:K)‖≤(2:ℝ)^(B*n) := by rw [map_intCast,Complex.norm_intCast]; exact_mod_cast bound
    have a := conjugate_bound (F i) (ne i) B (height i) _ (den i) φ
    rw [map_mul,norm_mul]
    have b : (2:ℝ)^B+1≤(2:ℝ)^(B+1) := by rw [pow_succ]; have := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=B); linarith
    apply (mul_le_mul z (a.trans b) (norm_nonneg _) (by positivity)).trans_eq
    rw [←pow_add]; congr 1

end CubicIntegralCoordinates
