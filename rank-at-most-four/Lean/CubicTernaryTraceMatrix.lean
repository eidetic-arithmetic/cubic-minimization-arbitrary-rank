import CubicTernaryPowerSignature
import CubicTraceRelations
namespace CubicTernaryTraceMatrix
open NumberField CubicNormCertificates CubicPolyhedra TernaryConjugateAxes CubicTernaryPowerSignature
open scoped NumberField BigOperators Matrix
variable {K : Type*} [Field K] [NumberField K]

noncomputable def matrix (u : Fin 3 → 𝓞 K) (t : 𝓞 K) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => Algebra.trace ℤ (𝓞 K) ((t^j.val)*u i)

theorem entry (u : Fin 3 → 𝓞 K) (t : 𝓞 K) (i j : Fin 3) :
    (matrix u t i j:ℚ)=Algebra.trace ℚ K ((t:K)^j.val*(u i:K)) := Algebra.coe_trace_int (t^j.val*u i)

theorem entries (degree : Module.finrank ℚ K=3) (u : Fin 3 → 𝓞 K) (t : 𝓞 K) (B : ℕ)
    (hu : ∀ (φ : K →+* ℂ) i,‖φ (u i:K)‖≤(2:ℝ)^B) (ht : ∀ φ : K →+* ℂ,‖φ (t:K)‖≤(2:ℝ)^B) :
    ∀ i j,|matrix u t i j|≤(2:ℤ)^(3*B+2) := by
  classical
  intro i j
  have tr := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=(t:K)^j.val*(u i:K))
  rw [←entry] at tr
  have eq : (matrix u t i j:ℂ)=∑ φ : K →ₐ[ℚ] ℂ,φ ((t:K)^j.val*(u i:K)) := by simpa using tr
  have cap (φ : K →ₐ[ℚ] ℂ) : ‖φ ((t:K)^j.val*(u i:K))‖≤(2:ℝ)^(3*B) := by
    rw [map_mul,map_pow,norm_mul,norm_pow]
    have a := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ht φ.toRingHom) j.val) (hu φ.toRingHom i) (norm_nonneg _) (by positivity)
    apply a.trans; rw [←pow_mul,←pow_add]; apply pow_le_pow_right₀ (by norm_num)
    have := Nat.mul_le_mul_left B (show j.val≤2 by omega); omega
  have bound : ‖(matrix u t i j:ℂ)‖≤(2:ℝ)^(3*B+2) := by
    rw [eq]; apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun φ _ => cap φ)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,AlgHom.card,degree,nsmul_eq_mul]
    rw [pow_add _ _ 2]; norm_num; linarith only [show (0:ℝ)≤2^(3*B) by positivity]
  rw [Complex.norm_intCast] at bound; exact_mod_cast bound

noncomputable def lin (p : PowerBasis ℚ K) (q : Fin 3 → ℚ) := ∑ i,q i • p.gen^i.val

theorem coordinates (p : PowerBasis ℚ K) (b : Basis (Fin 3) ℚ K) (D : ℤ)
    (u : Fin 3 → 𝓞 K) (hu : ∀ i,(u i:K)=(D:K)*b i) (t : 𝓞 K) (ht : (t:K)=p.gen)
    (q : Fin 3 → ℚ) : ((matrix u t).map (Int.castRingHom ℚ)).mulVec q =
      (D:ℚ) • traceCoordinates (b : Fin 3 → K) (lin p q) := by
  funext i
  change (∑ j,((matrix u t i j:ℤ):ℚ)*q j)=(D:ℚ)*Algebra.trace ℚ K ((∑ j,q j • p.gen^j.val)*b i)
  simp only [entry,ht,hu,Finset.sum_mul,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [show p.gen^j.val*((D:K)*b i)=(D:ℚ) • (p.gen^j.val*b i) by simp [Algebra.smul_def]; ring,
    smul_mul_assoc,map_smul,map_smul]; simp; ring

theorem nonsingular (p : PowerBasis ℚ K) (dim : p.dim=3) (b : Basis (Fin 3) ℚ K) (D : ℤ) (dn : D≠0)
    (u : Fin 3 → 𝓞 K) (hu : ∀ i,(u i:K)=(D:K)*b i) (t : 𝓞 K) (ht : (t:K)=p.gen) :
    (matrix u t).det≠0 := by
  classical
  let M := matrix u t
  let A := M.map (Int.castRingHom ℚ)
  have bij := trace_bijective b (p.finrank.trans dim)
  have inj : Function.Injective A.mulVec := by
    intro q r eq
    rw [show A.mulVec q=_ from coordinates p b D u hu t ht q,
      show A.mulVec r=_ from coordinates p b D u hu t ht r] at eq
    have nz : (D:ℚ)≠0 := by exact_mod_cast dn
    have same : lin p q=lin p r := bij.1 ((smul_right_injective _ nz) eq)
    have V (x : Fin 3 → ℚ) : lin p x=(powers p dim).equivFun.symm x := by
      rw [Basis.equivFun_symm_apply]; simp [lin,at_power]
    rw [V,V] at same; exact (powers p dim).equivFun.symm.injective same
  have nd := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  intro hz; apply nd; change (M.map (Int.castRingHom ℚ)).det=0
  exact ((Int.castRingHom ℚ).map_det M).symm.trans (by rw [show M.det=0 from hz,map_zero])
end CubicTernaryTraceMatrix
