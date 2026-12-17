import CubicPowerAxis
import CubicOrientedPowerChart

namespace CubicNormAxisOrientation
open NumberField CubicPolyhedra CubicNormCertificates CubicPrincipalStates CubicOrderBalance CubicNormPolyhedron
open CubicCertificateLattice CubicDenseCertificates CubicIntegerJets TernarySlices
open CubicTernaryAffineNorm CubicOrientedPowerChart CubicStrictCellFaces CubicTernaryTraceMatrix
open scoped Matrix NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem columns (g : Input 3) (M : Mat) (D k a b c : ℤ) {θ u v : ℝ} (sig : Signature a b c θ u v)
    (det : M.det≠0) (kn : k≠0) (dp : 0<D) (cop : ∀ j,0≤leadZ g (axisZ j))
    (factor : ∀ x : Vec,M.det^3*leadZ g x=k*(orderNorm a b c).val (M.adjugate.mulVec x)) :
    ∀ j,0<realValue θ ((linear M D k).transpose j) := by
  let A := linear M D k
  have val := valid M det D k dp kn
  have inj : Function.Injective A.mulVec := by
    intro x y e
    have h := congrArg A.adjugate.mulVec e
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at h
    exact smul_right_injective _ val.1 h
  intro j
  let x := axisZ (n:=3) j
  have one (M : Mat) : M.mulVec x=M.transpose j := by ext i; simp [x,axisZ,Matrix.mulVec,dotProduct,mul_ite]
  have pos := leading g M k a b c factor x
  have n0 : 0≤(orderNorm a b c).val (direction M k • M.adjugate.mulVec x) :=
    nonneg_of_mul_nonneg_right (pos ▸ mul_nonneg (by positivity : 0≤M.det^6) (cop j)) val.2.2
  have nn : 0≤(orderNorm a b c).val (A.mulVec x) := by
    change 0≤(orderNorm a b c).val (((direction M k*D) • M.adjugate).mulVec x)
    rw [Matrix.smul_mulVec_assoc,mul_comm,←smul_smul,norm_scale]; exact mul_nonneg (pow_nonneg dp.le _) n0
  have r := le_of_not_gt (mt (norm_negative sig _).mpr (not_lt.mpr nn))
  rw [←one A]; apply lt_of_le_of_ne r
  intro z; have v0 := sig.independent _ z.symm
  have h := inj (v0.trans (Matrix.mulVec_zero A).symm)
  have h1 := congrFun h j; simp [x,axisZ] at h1

theorem restore (A : Mat) (det : A.det≠0) (u v : ℝ) :
    (A.map (Int.castRingHom ℝ)).mulVec (axisParameter A u v)=axis u v := by
  let Q := Int.castRingHom ℚ
  have e : Q.mapMatrix A * backward A=1 := by
    change Q.mapMatrix A * ((A.det:ℚ)⁻¹ • Q.mapMatrix A.adjugate)=1
    rw [mul_smul_comm,←map_mul,Matrix.mul_adjugate]
    have m : Q.mapMatrix (A.det • (1:Mat))=(A.det:ℚ) • (1:Matrix (Fin 3) (Fin 3) ℚ) := by
      ext i j
      change ((A.det*(1:Mat) i j:ℤ):ℚ)=(A.det:ℚ)*(1:Matrix (Fin 3) (Fin 3) ℚ) i j
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    rw [m,inv_smul_smul₀ (by exact_mod_cast det : (A.det:ℚ)≠0)]
  let R := Rat.castHom ℝ
  have er := congrArg R.mapMatrix e
  rw [map_mul,map_one] at er
  have eq : (R.mapMatrix (Q.mapMatrix A))=A.map (Int.castRingHom ℝ) := by ext i j; simp [R,Q]
  rw [eq] at er
  unfold axisParameter
  rw [Matrix.mulVec_mulVec]; exact (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.mulVec (axis u v)) er).trans (Matrix.one_mulVec _)

theorem positive (A : Mat) (det : A.det≠0) (θ u v w : ℝ) (vp : 0<v)
    (d : Fin 3 → ℝ) (dp : ∀ i,0<d i) (ray : axisParameter A u v=w • d)
    (cols : ∀ i,0<realValue θ (A.transpose i)) : ∀ i,0<axisParameter A u v i := by
  let z := axisParameter A u v
  have eq := restore A det u v
  have value := congrArg (fun x : Fin 3 → ℝ => x 0+θ*x 1+θ^2*x 2) eq
  have f : ∑ j,realValue θ (A.transpose j)*z j=(θ-u)^2+v^2 := by
    simp [z,Matrix.mulVec,dotProduct,Fin.sum_univ_three,axis,realValue] at value ⊢
    linear_combination value
  have wp : 0<w := by
    by_contra! non
    have bounds := Finset.sum_nonpos (s:=Finset.univ) (fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (cols j).le (show z j≤0 by rw [show z=w • d from ray]; exact mul_nonpos_of_nonpos_of_nonneg non (dp j).le))
    rw [f] at bounds; nlinarith [sq_pos_of_pos vp,sq_nonneg (θ-u)]
  rw [ray]; exact fun i => mul_pos wp (dp i)
end CubicNormAxisOrientation
