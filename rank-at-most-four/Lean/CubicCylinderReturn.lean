import CubicNormPolyhedron
import LogRounding

/-! Quantitative returns for translated full lattices in a cubic order of
signature (1,1). One small nonzero order element supplies a full sublattice
adapted to the cylinder; no unit or recurrence bound is used. -/
namespace CubicCylinderReturn
open CubicNormCertificates CubicPrincipalStates CubicOrderBalance CubicCertificateBounds
open CubicNormNormalization CubicMinkowskiBalance CubicDenseCertificates CubicNormCompleteness
open CubicOrderUnitBound CubicCertificateLattice
abbrev RMat := Matrix (Fin 3) (Fin 3) ℝ
def emb (θ u v : ℝ) : RMat := (rows θ u v).transpose
def lift (x : Vec) : Triple := fun i => (x i : ℝ)
def places (θ u v : ℝ) (x : Vec) : Triple := (emb θ u v).mulVec (lift x)
def asReal (M : Mat) : RMat := M.map (Int.castRingHom ℝ)
theorem lift_mul (M : Mat) (x : Vec) : lift (M.mulVec x)=(asReal M).mulVec (lift x) := by
  ext i; simp [lift,asReal,Matrix.mulVec,dotProduct]
theorem places_eq (θ u v : ℝ) (z : Vec) :
    places θ u v z= ![realValue θ z,CubicNormNormalization.realPart u v z,imagPart u v z] := by
  ext i; fin_cases i <;> simp [places,emb,lift,rows,realValue,CubicNormNormalization.realPart,imagPart,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

private def action (x : Triple) : RMat := !![x 0,0,0;0,x 1,-x 2;0,x 2,x 1]
private theorem intertwine {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) :
    emb θ u v * asReal (mult a b c z)=action (places θ u v z)*emb θ u v := by
  rw [places_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [emb,rows,asReal,action,Matrix.mul_apply,Fin.sum_univ_three,mult,columns,realValue,CubicNormNormalization.realPart,imagPart,
      σ.constant,σ.linear,σ.quadratic] <;> ring

private theorem round_matrix (M : RMat) (det : M.det≠0) (target radius : Triple)
    (h : ∀ i j,|M i j|≤radius i) :
    ∃ k : Vec, ∀ i, |target i - M.mulVec (lift k) i| ≤ 3*radius i := by
  let w := M⁻¹.mulVec target
  let k : Vec := CubicLattice.roundedCoefficients w
  have eq : M.mulVec w=target := by
    dsimp [w]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),Matrix.one_mulVec]
  refine ⟨k,fun i => ?_⟩
  have id : target i-M.mulVec (lift k) i=∑ j,M i j*(w j-(lift k) j) := by
    conv_lhs => lhs; rw [←eq]
    simp [Matrix.mulVec,dotProduct,mul_sub,Finset.sum_sub_distrib]
  rw [id]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 3,radius i := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      have err : |w j-(lift k) j|≤1 := (CubicLattice.coefficient_rounding_error w j).trans (by norm_num)
      simpa using mul_le_mul (h i j) err (abs_nonneg _) ((abs_nonneg _).trans (h i j))
    _ = _ := by simp [Fin.sum_univ_three]

theorem power_entries {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) :
    ∀ i j,|emb θ u v i j| ≤ 128*((H:ℝ)+1)^2 := by
  let K := (H:ℝ)+1
  have k : 1≤K := by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have cap (j : ℤ) (hj : |j|≤H) : |(j:ℝ)|≤K :=
    (by exact_mod_cast hj : |(j:ℝ)|≤(H:ℝ)).trans (by dsimp [K]; linarith)
  obtain ⟨r,s,t⟩ := root_sizes σ K k (cap _ ha) (cap _ hb) (cap _ hc)
  have k2 := one_le_pow₀ k (n:=2)
  have k1 : K≤K^2 := by nlinarith only [mul_nonneg (by linarith : 0≤K) (sub_nonneg.mpr k)]
  have s2 := pow_le_pow_left₀ (abs_nonneg _) s 2
  have t2 := pow_le_pow_left₀ (abs_nonneg _) t 2
  have r2 := pow_le_pow_left₀ (abs_nonneg _) r 2
  have st := mul_le_mul s t (abs_nonneg _) (by linarith : 0≤4*K)
  have diff : |u^2-v^2|≤128*K^2 := by
    have hh := abs_sub (u^2) (v^2)
    rw [abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg v)] at hh
    nlinarith only [hh,s2,t2,sq_abs u,sq_abs v,sq_nonneg K]
  intro i j; change _≤128*K^2
  fin_cases i <;> fin_cases j <;> norm_num [emb,rows,abs_mul,abs_pow] <;>
    nlinarith only [k,k2,k1,r,s,t,r2,st,diff,sq_abs θ,sq_nonneg K]

/-- Every translated full integral coset meets every anisotropic box of these
radii about an arbitrary target. The scale is free and the height constant
is polynomial in the order height and the coset index. -/
theorem coset_box {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H)
    (A : Mat) (det : A.det≠0) (off : Vec) (target : Triple) (t : ℝ) (ht : 0<t) :
    ∃ y : Vec, ∀ i, |target i-places θ u v (off+A.mulVec y) i| ≤
      radii (3072*|(A.det:ℝ)| *((H:ℝ)+1)^3) t i := by
  let E := emb θ u v
  let B := 4*((H:ℝ)+1)
  let K := 128*((H:ℝ)+1)^2
  let d : ℝ := A.det
  have cov : |(Matrix.of (powerBasis θ u v σ.pos)).det|<B^3 := by
    rw [volume_parameter]; simpa [B] using covolume_bound σ H ha hb hc
  obtain ⟨z,hz,box⟩ := box_point _ B t (by dsimp [B]; positivity) ht cov
  have identical : coords (powerBasis θ u v σ.pos) z=places θ u v z := by
    rw [coordinate,places_eq]; rfl
  rw [identical] at box
  let p := places θ u v z
  let N := mult a b c z
  let M : RMat := d • (E*asReal N)
  have index : d≠0 := by dsimp [d]; exact_mod_cast det
  have normNZ : N.det≠0 := by
    intro h
    have hn := norm_formula σ z
    have norm0 : (orderNorm a b c).val z=0 := (orderNorm_val a b c z).trans h
    rw [norm0,Int.cast_zero] at hn
    have lo := norm_lower σ z hz
    have eq0 : coords (powerBasis θ u v σ.pos) z 0=realValue θ z := by rw [coordinate]; rfl
    rw [eq0] at lo
    rcases mul_eq_zero.mp hn.symm with hr|hr <;> rw [hr] at lo <;> norm_num at lo
  have md : M.det≠0 := by
    have ed : E.det≠0 := by
      dsimp [E,emb]; rw [Matrix.det_transpose,determinant]; have := σ.pos; positivity
    have nd : (asReal N).det≠0 := by
      change ((Int.castRingHom ℝ).mapMatrix N).det≠0
      rw [←RingHom.map_det]; change (N.det:ℝ)≠0; exact_mod_cast normNZ
    dsimp [M]; rw [Matrix.det_smul,Matrix.det_mul]; exact mul_ne_zero (pow_ne_zero _ index) (mul_ne_zero ed nd)
  let r := radii B t
  have hb0 : 0≤B := by dsimp [B]; positivity
  have hk : 0≤K := by dsimp [K]; positivity
  have entries (i j) : |E i j|≤K := power_entries σ H ha hb hc i j
  have pr (i) : |p i|≤r i := box i
  have equiv : E*asReal N=action p*E := intertwine σ z
  have bound (i j) : |M i j|≤|d| *(2*(r i*K)) := by
    change |d*(E*asReal N) i j|≤_
    rw [abs_mul,equiv]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have part (k l : Fin 3) : |p k*E l j|≤r k*K := by
      rw [abs_mul]; exact mul_le_mul (pr k) (entries l j) (abs_nonneg _) ((abs_nonneg _).trans (pr k))
    have trans : r 2=r 1 := rfl
    fin_cases i
    · simpa [action,Matrix.mul_apply,Fin.sum_univ_three] using
        (part 0 0).trans (by nlinarith only [mul_nonneg ((abs_nonneg _).trans (pr 0)) hk] : r 0*K≤2*(r 0*K))
    · simp [action,Matrix.mul_apply,Fin.sum_univ_three]
      calc _ ≤ |p 1*E 1 j|+|p 2*E 2 j| := abs_sub _ _
           _ ≤ _ := by linarith only [part 1 1,trans ▸ part 2 2]
    · simp [action,Matrix.mul_apply,Fin.sum_univ_three]
      calc _ ≤ |p 2*E 1 j|+|p 1*E 2 j| := abs_add _ _
           _ ≤ _ := by linarith only [part 2 1,trans.symm ▸ part 1 2]
  obtain ⟨k,err⟩ := round_matrix M md (target-places θ u v off) _ bound
  obtain ⟨y,hy⟩ := det_multiples A (N.mulVec k)
  change A.mulVec y=A.det • N.mulVec k at hy
  have eq : places θ u v (off+A.mulVec y)=places θ u v off + M.mulVec (lift k) := by
    rw [hy]; unfold places
    rw [show lift (off+A.det • N.mulVec k)=lift off+d • lift (N.mulVec k) by ext i; simp [lift,d]]
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,lift_mul]
    dsimp only [M,E]; rw [Matrix.smul_mulVec_assoc,Matrix.mulVec_mulVec]
  refine ⟨y,fun i => ?_⟩
  rw [eq,Pi.add_apply,←sub_sub]
  apply (err i).trans
  change 3*(|d| *(2*(r i*K)))≤_
  fin_cases i <;> simp [r,radii,B,d,K] <;> apply le_of_eq <;> ring
end CubicCylinderReturn
