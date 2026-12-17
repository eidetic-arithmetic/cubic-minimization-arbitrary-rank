import CubicBeyondThree
import Lean.Util.CollectAxioms

namespace CubicNormNormalization
open CubicNormCertificates CubicCertificateLattice CubicNormCompleteness CubicDenseCertificates
open CubicPrincipalStates CubicOrderBalance CubicOrderUnitBound CubicCongruentUnit CubicBalancedHeights

theorem product_comm (a b c : ℤ) (u x : Vec) :
    (mult a b c u).mulVec x=(mult a b c x).mulVec u := by
  ext i; fin_cases i <;> simp [mult,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

def action (U : Matˣ) (k : ℤ) (x : Vec) : Vec := ((U^k:Matˣ):Mat).mulVec x

theorem step (U : Matˣ) (k : ℤ) (x : Vec) : action U (k+1) x=(U:Mat).mulVec (action U k x) := by
  rw [action,show k+1=1+k by omega,zpow_add,zpow_one,Units.val_mul,←Matrix.mulVec_mulVec]; rfl

/-- A represented positive norm has a representative in the very same input
coset whose real evaluation lies in the controlled fundamental interval. -/
theorem normalize {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (H : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H)
    (np : 0<(orderNorm a b c).val (off+A.mulVec y)) :
    ∃ y' : Vec,(orderNorm a b c).val (off+A.mulVec y')=(orderNorm a b c).val (off+A.mulVec y) ∧
      1≤realValue θ (off+A.mulVec y') ∧ realValue θ (off+A.mulVec y')<unitCap (4*(H+1))^(A.det.natAbs^3) := by
  let D := A.det.natAbs
  have hD : 0<D := Int.natAbs_pos.mpr det
  obtain ⟨e,ne,cong,lo,hi⟩ := congruent_unit σ H D hD ha hb hc
  let M := mult a b c e
  have dm : M.det=1 := (orderNorm_val a b c e).symm.trans ne
  obtain ⟨U,hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (dm ▸ isUnit_one)
  let z := off+A.mulVec y
  let Z (k : ℤ) := action U k z
  have Z0 : Z 0=z := by simp [Z,action]
  have Zs (k : ℤ) : Z (k+1)=M.mulVec (Z k) := (step U k z).trans (hu ▸ rfl)
  have nm (k : ℤ) : (orderNorm a b c).val (Z (k+1))=(orderNorm a b c).val (Z k) := by
    rw [Zs,CubicNormCompleteness.norm_mul,ne,one_mul]
  have ns (k : ℤ) : (orderNorm a b c).val (Z k)=(orderNorm a b c).val z := by
    induction k using Int.induction_on with
    | hz => rw [Z0]
    | hp k ih => exact (nm k).trans ih
    | hn k ih => simpa using (nm (-(k:ℤ)-1)).symm.trans (by simpa using ih)
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  let E := realValue θ e
  have Epos : 0<E := by dsimp [E]; linarith
  have ss (k : ℤ) : realValue θ (Z (k+1))=E*realValue θ (Z k) := by
    rw [Zs]; exact real_product a b c θ root e (Z k)
  have sr (k : ℤ) : realValue θ (Z k)=E^k*realValue θ z := by
    induction k using Int.induction_on with
    | hz => simp [Z0]
    | hp k ih => rw [ss,ih,zpow_add_one₀ Epos.ne']; ring
    | hn k ih =>
      apply mul_left_cancel₀ Epos.ne'
      have h := ss (-(k:ℤ)-1)
      rw [show -(k:ℤ)-1+1= -(k:ℤ) by omega,ih] at h
      rw [←h,zpow_sub_one₀ Epos.ne']; field_simp; ring
  choose l hl using cong
  have ec : e=seed+(D:ℤ) • l := by
    ext i; change e i=seed i+(D:ℤ)*l i; linarith only [hl i]
  have cs (k : ℤ) (i) : Int.ModEq A.det (Z k i) (Z (k+1) i) := by
    apply Int.modEq_iff_dvd.mpr
    have he : Z (k+1)=Z k+(D:ℤ) • (mult a b c (Z k)).mulVec l := by
      rw [Zs,show M=mult a b c e from rfl,product_comm,ec,Matrix.mulVec_add,at_seed,Matrix.mulVec_smul]
    rw [he]
    change A.det∣Z k i+(D:ℤ)*((mult a b c (Z k)).mulVec l i)-Z k i
    rw [add_sub_cancel_left]
    apply dvd_mul_of_dvd_left _ _
    exact Int.dvd_natAbs_self
  have cg (k : ℤ) (i) : Int.ModEq A.det (z i) (Z k i) := by
    induction k using Int.induction_on with
    | hz => rw [Z0]
    | hp k ih => exact ih.trans (cs k i)
    | hn k ih => exact ih.trans (by simpa using (cs (-(k:ℤ)-1) i).symm)
  have zp : 0<realValue θ z := by
    have hpos : (0:ℝ)<(orderNorm a b c).val z := by exact_mod_cast np
    rw [norm_formula σ] at hpos
    exact pos_of_mul_pos_left hpos (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨k,hk,ku⟩ := exists_mem_Ico_zpow zp (by dsimp [E]; linarith : 1<E)
  have ep := zpow_pos Epos k
  have key : realValue θ (Z (-k))=realValue θ z/E^k := by rw [sr,zpow_neg]; ring
  have one : 1≤realValue θ (Z (-k)) := by rw [key]; exact (one_le_div ep).2 hk
  have up : realValue θ (Z (-k))<E := by
    rw [key]; apply (div_lt_iff₀ ep).2
    simpa [zpow_add_one₀ Epos.ne',mul_comm] using ku
  obtain ⟨y',eq⟩ := coset_of_residue A off (Z (-k)) z y rfl (cg (-k))
  rw [eq] at one up
  exact ⟨y',eq ▸ ns (-k),one,up.trans_le hi⟩

set_option maxHeartbeats 1200000 in
/-- A uniform linear stage budget in the bits of the order coefficients and
the scalar modulus. It bounds the logarithm of the normalized witness. -/
theorem log_cap (H D S : ℕ) (hH : H≤2^S) (hD : D≤2^S) :
    Real.log (unitCap (4*(H+1))^(D^3))≤(2:ℝ)^(36*(S+5)) := by
  let B := 4*(H+1)
  let W : ℕ := 2*B
  let K := factor B
  let L := stateCap B
  have w : W≤2^(S+4) := by
    dsimp [W,B]; rw [pow_add]; norm_num; have := Nat.one_le_two_pow (n:=S); omega
  have w3 : W^3≤2^(3*(S+4)) := by rw [Nat.mul_comm 3,pow_mul]; exact Nat.pow_le_pow_left w _
  have k : K≤2^(2+3*(S+4)) := by
    change 4*W^3≤_; rw [pow_add]; exact Nat.mul_le_mul_left 4 w3
  have l : L≤2^(9*(3*(S+4)+1)) := by
    change (W^3+1)^9≤_; rw [Nat.mul_comm 9,pow_mul]
    apply Nat.pow_le_pow_left; rw [pow_succ 2 (3*(S+4))]
    have := Nat.one_le_two_pow (n:=3*(S+4)); omega
  have d : D^3≤2^(3*S) := by rw [Nat.mul_comm 3,pow_mul]; exact Nat.pow_le_pow_left hD _
  have kl : L*K≤2^(9*(3*(S+4)+1)+(2+3*(S+4))) := by rw [pow_add]; exact Nat.mul_le_mul l k
  have ww : 3*W≤2^(9*(3*(S+4)+1)+(2+3*(S+4))) := by
    have hh : 3*W≤2^(2+(S+4)) := by rw [pow_add]; exact Nat.mul_le_mul (by decide : 3≤2^2) w
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have both : 3*W+L*K≤2^((9*(3*(S+4)+1)+(2+3*(S+4)))+1) := by rw [pow_succ 2 (9*(3*(S+4)+1)+(2+3*(S+4)))]; omega
  have allcap : D^3*(3*W+L*K)≤2^(36*(S+5)) := by
    have H := Nat.mul_le_mul d both
    rw [←pow_add] at H
    exact H.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have wp : W≠0 := Nat.mul_ne_zero (by decide : 2≠0) (Nat.mul_ne_zero (by decide : 4≠0) (Nat.succ_ne_zero H))
  have kp : K≠0 := Nat.mul_ne_zero (by decide : 4≠0) (pow_ne_zero 3 wp)
  have eu : unitCap B=(W:ℝ)^3*(K:ℝ)^L := by rfl
  change Real.log (unitCap B^(D^3))≤_
  rw [Real.log_pow,eu,Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr wp)) (pow_ne_zero _ (Nat.cast_ne_zero.mpr kp)),Real.log_pow,Real.log_pow]
  have wlog : Real.log (W:ℝ)≤W := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero wp))).trans (sub_le_self _ zero_le_one)
  have klog : Real.log (K:ℝ)≤K := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero kp))).trans (sub_le_self _ zero_le_one)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left wlog (by norm_num : (0:ℝ)≤3)) (mul_le_mul_of_nonneg_left klog (Nat.cast_nonneg L))) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) D) 3)
  push_cast
  exact hh.trans (by exact_mod_cast allcap)

theorem normalized_schedule {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (H S : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H)
    (bits : H≤2^S) (modulus : A.det.natAbs≤2^S) (np : 0<(orderNorm a b c).val (off+A.mulVec y)) :
    ∃ y' : Vec,(orderNorm a b c).val (off+A.mulVec y')=(orderNorm a b c).val (off+A.mulVec y) ∧
      ∃ t : ℕ → ℝ,t (36*(S+5))=realValue θ (off+A.mulVec y') ∧ 1≤t 0 ∧ t 0≤Real.exp 1 ∧
        (∀ i,1≤t i) ∧ ∀ i,t (i+1)=(t i)^2 := by
  obtain ⟨y',eq,lo,hi⟩ := normalize σ A off y det H ha hb hc np
  exact ⟨y',eq,schedule _ _ lo ((Real.log_le_log (zero_lt_one.trans_le lo) hi.le).trans (log_cap _ _ _ bits modulus))⟩

/-- In terms of the binary widths of the actual coefficients and lattice
entries, every soluble input admits a normalized representative with this linear schedule. -/
theorem input_schedule {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (det : A.det≠0) (S : ℕ) (ha : |a|≤(2:ℤ)^S)
    (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S) (hA : ∀ i j,|A i j|≤(2:ℤ)^S)
    (np : 0<(orderNorm a b c).val (off+A.mulVec y)) :
    ∃ y' : Vec,(orderNorm a b c).val (off+A.mulVec y')=(orderNorm a b c).val (off+A.mulVec y) ∧
      ∃ t : ℕ → ℝ,t (36*(3*S+8))=realValue θ (off+A.mulVec y') ∧ 1≤t 0 ∧ t 0≤Real.exp 1 ∧
        (∀ i,1≤t i) ∧ ∀ i,t (i+1)=(t i)^2 := by
  have d := CubicTranslationHeight.det_bound A (show (0:ℤ)≤2^S by positivity) hA
  have d' : A.det.natAbs≤2^(3*S+3) := by
    have h : (2:ℤ)^(3*S+3)=((2:ℤ)^S)^3*8 := by rw [Nat.mul_comm 3 S,pow_add,pow_mul]; norm_num
    have hh : |A.det|≤(2:ℤ)^(3*S+3) := by rw [h]; nlinarith only [d,pow_nonneg (show (0:ℤ)≤2^S by positivity) 3]
    rw [←Int.natCast_natAbs] at hh; exact_mod_cast hh
  exact normalized_schedule σ A off y det (2^S) (3*S+3) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (Nat.pow_le_pow_right (by decide) (by omega)) d' np

/-- Express the quotient of one principal generator by the square of its
predecessor with an explicit integral numerator and denominator. -/
theorem cleared_ratio (a b c : ℤ) (x y : Vec) :
    ∃ p : Vec,(mult a b c p).mulVec ((mult a b c x).mulVec x)=((orderNorm a b c).val x)^2 • y := by
  let M := mult a b c x
  let N := (orderNorm a b c).val x
  have equation (z : Vec) : M.mulVec (M.adjugate.mulVec z)=N • z := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
    rw [show M.det=N from (orderNorm_val a b c x).symm]
  refine ⟨M.adjugate.mulVec (M.adjugate.mulVec y),?_⟩
  rw [product_comm,mult_mul,←Matrix.mulVec_mulVec]
  change M.mulVec (M.mulVec (M.adjugate.mulVec (M.adjugate.mulVec y)))=N^2 • y
  rw [equation,Matrix.mulVec_smul,equation,smul_smul,pow_two]

theorem real_smul (θ : ℝ) (k : ℤ) (z : Vec) : realValue θ (k • z)=(k:ℝ)*realValue θ z := by
  simp [realValue]; ring

/-- For generators balanced at adjacent scales the integral numerator has a
controlled real embedding, with the denominator equal to the square norm. -/
theorem balanced_ratio {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (x y : Vec) (B t : ℝ) (hB : 1≤B) (ht : 0<t) (w w' : ℝ)
    (old : Balanced B t (realValue θ x) w) (next : Balanced B (t^2) (realValue θ y) w') :
    ∃ p : Vec,(mult a b c p).mulVec ((mult a b c x).mulVec x)=((orderNorm a b c).val x)^2 • y ∧
      realValue θ p≤(((orderNorm a b c).val x:ℝ)^2)*B^5 := by
  obtain ⟨p,eq⟩ := cleared_ratio a b c x y
  refine ⟨p,eq,?_⟩
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  have h := congrArg (realValue θ) eq
  rw [real_product a b c θ root,real_product a b c θ root,real_smul,Int.cast_pow] at h
  have q := (ratio _ _ _ _ _ _ hB ht old next).1
  have sp : 0<realValue θ x := (div_pos ht (by nlinarith only [hB] : 0<B^2)).trans_le old.1
  apply le_of_mul_le_mul_right (a:=(realValue θ x)^2) _ (sq_pos_of_pos sp)
  rw [show realValue θ p*realValue θ x^2=(((orderNorm a b c).val x:ℝ)^2)*realValue θ y by
    simpa only [pow_two] using h,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos sp)).mp q) (sq_nonneg _)

def realPart (u v : ℝ) (z : Vec) : ℝ := z 0+u*z 1+(u^2-v^2)*z 2
def imagPart (u v : ℝ) (z : Vec) : ℝ := v*z 1+2*u*v*z 2
def complexSquare (u v : ℝ) (z : Vec) : ℝ := realPart u v z^2+imagPart u v z^2

theorem complex_product {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (x y : Vec) :
    complexSquare u v ((mult a b c x).mulVec y)=complexSquare u v x*complexSquare u v y := by
  have re : realPart u v ((mult a b c x).mulVec y)=realPart u v x*realPart u v y-imagPart u v x*imagPart u v y := by
    simp [realPart,imagPart,mult,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three,σ.constant,σ.linear,σ.quadratic]; ring
  have im : imagPart u v ((mult a b c x).mulVec y)=realPart u v x*imagPart u v y+imagPart u v x*realPart u v y := by
    simp [realPart,imagPart,mult,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three,σ.constant,σ.linear,σ.quadratic]; ring
  simp only [complexSquare,re,im]; ring

theorem complex_smul (u v : ℝ) (k : ℤ) (x : Vec) :
    complexSquare u v (k • x)=(k:ℝ)^2*complexSquare u v x := by
  simp [complexSquare,realPart,imagPart]; ring

/-- Both conjugate sizes of the very same integral numerator have
bounds independent of the scale. -/
theorem both_embeddings {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (x y : Vec) (B t : ℝ) (hB : 1≤B) (ht : 0<t)
    (old : Balanced B t (realValue θ x) (complexSquare u v x))
    (next : Balanced B (t^2) (realValue θ y) (complexSquare u v y)) :
    ∃ p : Vec,(mult a b c p).mulVec ((mult a b c x).mulVec x)=((orderNorm a b c).val x)^2 • y ∧
      realValue θ p≤(((orderNorm a b c).val x:ℝ)^2)*B^5 ∧
      complexSquare u v p≤(((orderNorm a b c).val x:ℝ)^2)^2*B^4 := by
  obtain ⟨p,eq,realBound⟩ := balanced_ratio σ x y B t hB ht _ _ old next
  refine ⟨p,eq,realBound,?_⟩
  have h := congrArg (complexSquare u v) eq
  rw [complex_product σ,complex_product σ,complex_smul,Int.cast_pow] at h
  have hp : 0<B*t := mul_pos (by linarith) ht
  have pos : 0<complexSquare u v x := (one_div_pos.mpr hp).trans_le old.2.2.1
  have q := (ratio _ _ _ _ _ _ hB ht old next).2
  apply le_of_mul_le_mul_right (a:=(complexSquare u v x)^2) _ (sq_pos_of_pos pos)
  rw [show complexSquare u v p*complexSquare u v x^2=(((orderNorm a b c).val x:ℝ)^2)^2*complexSquare u v y by
    simpa only [pow_two] using h,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos pos)).mp q) (sq_nonneg _)

theorem lower_det {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) :
    1/2≤(rows θ u v).det := by
  let I : ℤ := -(c^2*b^2+4*b^3-4*a*c^3-27*a^2-18*a*b*c)
  have hd : 4*(rows θ u v).det^2=(I:ℝ) := by
    rw [determinant]; dsimp [I]; push_cast; exact discriminant σ
  have p : 0<(rows θ u v).det := by rw [determinant]; have := σ.pos; positivity
  have hi : 0<I := by exact_mod_cast (show (0:ℝ)<I by rw [←hd]; positivity)
  have hh : (1:ℝ)≤I := by exact_mod_cast (show 1≤I from hi)
  by_contra! hn
  nlinarith only [hd,hh,mul_pos (sub_pos.mpr hn) (add_pos (by norm_num : (0:ℝ)<1/2) p)]

theorem root_sizes {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (K : ℝ)
    (hK : 1≤K) (ha : |(a:ℝ)|≤K) (hb : |(b:ℝ)|≤K) (hc : |(c:ℝ)|≤K) :
    |θ|≤4*K ∧ |u|≤4*K ∧ |v|≤8*K := by
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  have r : |θ|≤4*K := by
    by_contra! large
    have one : 1≤|θ| := by linarith
    have sq := one_le_pow₀ one (n:=2)
    have lin : |θ|≤|θ|^2 := by nlinarith only [mul_nonneg (abs_nonneg θ) (sub_nonneg.mpr one)]
    have h := (abs_add ((a:ℝ)+b*θ) ((c:ℝ)*θ^2)).trans (add_le_add_right (abs_add (a:ℝ) ((b:ℝ)*θ)) _)
    rw [←root,abs_pow,abs_mul,abs_mul,abs_pow] at h
    have v1 := mul_le_mul hb lin (abs_nonneg θ) (by linarith : 0≤K)
    have v2 := mul_le_mul_of_nonneg_right hc (sq_nonneg |θ|)
    have v0 := (by simpa using mul_le_mul_of_nonneg_left sq (by linarith : 0≤K) : K≤K*|θ|^2)
    nlinarith only [h,ha,v0,v1,v2,mul_pos (sub_pos.mpr large) (sq_pos_of_pos (zero_lt_one.trans_le one)),mul_nonneg (by linarith : 0≤K) (sq_nonneg |θ|)]
  have ur : |u|≤4*K := by
    have h : 2*u=(c:ℝ)-θ := by rw [σ.quadratic]; ring
    have z := (abs_sub (c:ℝ) θ).trans (add_le_add hc r)
    rw [←h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at z; linarith
  have uv := mul_le_mul r ur (abs_nonneg _) (by linarith : 0≤4*K)
  rw [←abs_mul] at uv
  have vpos := σ.pos
  have b := σ.linear
  have bh := (abs_le.mp hb).1
  refine ⟨r,ur,?_⟩
  rw [abs_of_pos vpos]
  by_contra! h
  nlinarith only [uv,(abs_le.mp uv).1,b,bh,sq_nonneg u,
    mul_pos (sub_pos.mpr h) (by linarith : 0<v+8*K),mul_nonneg (by linarith : 0≤K) (sub_nonneg.mpr hK)]

theorem real_det_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (hH : 0≤H)
    (h : ∀ i j,|A i j|≤H) : |A.det|≤6*H^3 := by
  have term (i j k : Fin 3) : |A 0 i*A 1 j*A 2 k|≤H^3 := by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (h 0 i) (h 1 j) (abs_nonneg _) hH) (h 2 k) (abs_nonneg _) (mul_nonneg hH hH)
  have h₁ := abs_le.mp (term 0 1 2)
  have h₂ := abs_le.mp (term 0 2 1)
  have h₄ := abs_le.mp (term 1 0 2)
  have h₅ := abs_le.mp (term 1 2 0)
  have h₆ := abs_le.mp (term 2 0 1)
  have h₇ := abs_le.mp (term 2 1 0)
  rw [Matrix.det_fin_three,abs_le]; constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₄.1,h₄.2,h₅.1,h₅.2,h₆.1,h₆.2,h₇.1,h₇.2]

theorem inverse_height {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (z : Vec) (K P : ℝ)
    (hK : 1≤K) (ha : |(a:ℝ)|≤K) (hb : |(b:ℝ)|≤K) (hc : |(c:ℝ)|≤K)
    (hr : |realValue θ z|≤P) (hi : |realPart u v z|≤P) (hj : |imagPart u v z|≤P) :
    ∀ i,|(z i:ℝ)|≤12*(max (128*K^2) P)^3 := by
  obtain ⟨r,s,t⟩ := root_sizes σ K hK ha hb hc
  let A := (rows θ u v).transpose
  let Z : Fin 3 → ℝ := fun i => z i
  let T := max (128*K^2) P
  have k2 := one_le_pow₀ hK (n:=2)
  have k1 : K≤K^2 := by nlinarith only [mul_nonneg (by linarith : 0≤K) (sub_nonneg.mpr hK)]
  have s2 := pow_le_pow_left₀ (abs_nonneg _) s 2
  have t2 := pow_le_pow_left₀ (abs_nonneg _) t 2
  have r2 := pow_le_pow_left₀ (abs_nonneg _) r 2
  have st := mul_le_mul s t (abs_nonneg _) (by linarith : 0≤4*K)
  have upper (i j : Fin 3) : |A i j|≤T := by
    apply le_trans _ (le_max_left _ P)
    have diff : |u^2-v^2|≤128*K^2 := by
      have hh := abs_sub (u^2) (v^2)
      rw [abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg v)] at hh
      nlinarith only [hh,s2,t2,sq_abs u,sq_abs v,sq_nonneg K]
    fin_cases i <;> fin_cases j <;> norm_num [A,rows,abs_mul,abs_pow] <;>
      nlinarith only [hK,k2,k1,r,s,t,r2,st,diff,sq_abs θ,sq_nonneg K]
  have hz : A.mulVec Z= ![realValue θ z,realPart u v z,imagPart u v z] := by
    ext i; fin_cases i <;> simp [A,Z,rows,realValue,realPart,imagPart,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have val (i : Fin 3) : |A.mulVec Z i|≤T := by
    apply le_trans _ (le_max_right _ _); rw [hz]; fin_cases i <;> assumption
  have det := lower_det σ
  have half : 1/2≤A.det := by simpa [A] using det
  have eq : A.cramer (A.mulVec Z)=A.det • Z := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  intro i
  have bd : |A.cramer (A.mulVec Z) i|≤6*T^3 := by
    rw [Matrix.cramer_apply]; apply real_det_bound _ _ ((by positivity : 0≤128*K^2).trans (le_max_left _ _))
    intro j l; rw [Matrix.updateCol_apply]; split
    · exact val _
    · exact upper _ _
  rw [eq] at bd; change |A.det*Z i|≤_ at bd
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤A.det)] at bd
  change |Z i|≤12*T^3
  nlinarith only [bd,mul_le_mul_of_nonneg_right half (abs_nonneg (Z i))]

/-- Every balanced step has an integral numerator in the actual power basis,
with a linear bit bound. The denominator is the square of the old norm. -/
theorem numerator_bits {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (x y : Vec) (t : ℝ) (S : ℕ) (K : ℕ) (hk : 1≤K) (bits : K≤2^S)
    (ha : |a|≤K) (hb : |b|≤K) (hc : |c|≤K)
    (hn : 0<(orderNorm a b c).val x) (nh : (orderNorm a b c).val x≤K)
    (ht : 0<t) (old : Balanced K t (realValue θ x) (complexSquare u v x))
    (next : Balanced K (t^2) (realValue θ y) (complexSquare u v y)) :
    ∃ p : Vec,(mult a b c p).mulVec ((mult a b c x).mulVec x)=((orderNorm a b c).val x)^2 • y ∧
      (∀ i,|p i|≤(2:ℤ)^(25+21*S)) ∧ ((orderNorm a b c).val x)^2≤(2:ℤ)^(2*S) := by
  let N : ℝ := (orderNorm a b c).val x
  let B : ℝ := K
  have hB : 1≤B := by dsimp [B]; exact_mod_cast hk
  have nn : 0<N := by dsimp [N]; exact_mod_cast hn
  have nb : N≤B := by dsimp [N,B]; exact_mod_cast nh
  obtain ⟨p,eq,bs,bt⟩ := both_embeddings σ x y B t hB ht old next
  have root : θ^3=(a:ℝ)+b*θ+c*θ^2 := by rw [σ.constant,σ.linear,σ.quadratic]; ring
  have val := congrArg (realValue θ) eq
  rw [real_product a b c θ root,real_product a b c θ root,real_smul,Int.cast_pow] at val
  have sx : 0<realValue θ x := (div_pos ht (sq_pos_of_pos (zero_lt_one.trans_le hB))).trans_le old.1
  have sy : 0<realValue θ y := (div_pos (sq_pos_of_pos ht) (sq_pos_of_pos (zero_lt_one.trans_le hB))).trans_le next.1
  have sp : 0<realValue θ p := pos_of_mul_pos_left (val ▸ mul_pos (sq_pos_of_pos nn) sy) (mul_nonneg sx.le sx.le)
  have n2 := pow_le_pow_left₀ nn.le nb 2
  have n4 := pow_le_pow_left₀ (sq_nonneg N) n2 2
  have spb : |realValue θ p|≤B^7 := by
    rw [abs_of_pos sp]; exact bs.trans ((mul_le_mul_of_nonneg_right n2 (pow_nonneg (zero_le_one.trans hB) 5)).trans_eq (by ring))
  have c8 : complexSquare u v p≤B^8 :=
    bt.trans ((mul_le_mul_of_nonneg_right n4 (pow_nonneg (zero_le_one.trans hB) 4)).trans_eq (by ring))
  have part (r q : ℝ) (hr : r^2+q^2≤B^8) : |r|≤B^7 := by
    have h : |r|≤B^4 := by
      by_contra! bad
      have gt := mul_pos (sub_pos.mpr bad) (add_pos_of_nonneg_of_pos (abs_nonneg r) (pow_pos (zero_lt_one.trans_le hB) 4))
      nlinarith only [gt,hr,sq_abs r,sq_nonneg q]
    exact h.trans (pow_le_pow_right₀ hB (by decide))
  have ar : |(a:ℝ)|≤B := by dsimp [B]; exact_mod_cast ha
  have br : |(b:ℝ)|≤B := by dsimp [B]; exact_mod_cast hb
  have cr : |(c:ℝ)|≤B := by dsimp [B]; exact_mod_cast hc
  have bh := inverse_height σ p B (B^7) hB ar br cr spb (part _ _ c8)
    (part (imagPart u v p) (realPart u v p) (by rwa [add_comm]))
  have b7 : B^2≤B^7 := pow_le_pow_right₀ hB (by decide)
  have mx : max (128*B^2) (B^7)≤128*B^7 := max_le (by linarith) (by linarith [pow_nonneg (zero_le_one.trans hB) 7])
  have hi := pow_le_pow_left₀ ((by positivity : 0≤128*B^2).trans (le_max_left _ _)) mx 3
  have limit : 12*(128*B^7)^3≤(2:ℝ)^25*B^21 := by
    nlinarith only [pow_nonneg (zero_le_one.trans hB) 21]
  have hbits : B≤(2:ℝ)^S := by dsimp [B]; exact_mod_cast bits
  refine ⟨p,eq,?_,?_⟩
  · intro i
    have cap := (bh i).trans ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤12)).trans limit)
    have hh := cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hB) hbits 21) (by positivity : (0:ℝ)≤2^25))
    rw [←pow_mul,←pow_add,Nat.mul_comm S] at hh
    exact_mod_cast hh
  · have h := pow_le_pow_left₀ nn.le (nb.trans hbits) 2
    rw [←pow_mul,Nat.mul_comm S] at h; dsimp [N] at h; exact_mod_cast h

end CubicNormNormalization

open Lean Elab Command in
run_cmd do
  let claims := [`CubicNormNormalization.product_comm, `CubicNormNormalization.step,
    `CubicNormNormalization.normalize, `CubicNormNormalization.log_cap, `CubicNormNormalization.normalized_schedule, `CubicNormNormalization.input_schedule,
    `CubicNormNormalization.cleared_ratio, `CubicNormNormalization.real_smul, `CubicNormNormalization.balanced_ratio,
    `CubicNormNormalization.complex_product, `CubicNormNormalization.complex_smul, `CubicNormNormalization.both_embeddings,
    `CubicNormNormalization.lower_det, `CubicNormNormalization.root_sizes, `CubicNormNormalization.real_det_bound,
    `CubicNormNormalization.inverse_height, `CubicNormNormalization.numerator_bits]
  let (_, result) := ((claims.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} cubic order normalization and transport theorems and their transitive axiom dependencies."
