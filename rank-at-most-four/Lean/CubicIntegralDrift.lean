import CubicCylinderReturn
import CubicTranslationHeight

namespace CubicIntegralDrift
open CubicNormCertificates CubicCertificateLattice CubicOrderBalance CubicCertificateBounds
open CubicDenseCertificates CubicNormNormalization CubicCylinderReturn CubicPrincipalStates CubicNormPolyhedron
open scoped Matrix
noncomputable section

def basisCap (H : ℕ) : ℝ := 128*((H:ℝ)+1)^2
def rowCap (H : ℕ) : ℝ := 12*(basisCap H)^3
def cylinderCap (H : ℕ) : ℝ := 3072*((H:ℝ)+1)^3
def dualScale (H : ℕ) := 8*cylinderCap H*(rowCap H+1)
def gapDen (H : ℕ) := 4*cylinderCap H*(dualScale H)^2

def weights (θ u v : ℝ) (h : Vec) := (rows θ u v)⁻¹.mulVec (lift h)

theorem recover {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (h : Vec) :
    (rows θ u v).mulVec (weights θ u v h)=lift h := by
  rw [weights,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv,Matrix.one_mulVec]
  apply isUnit_iff_ne_zero.mpr; rw [determinant]; have := σ.pos; positivity

theorem integral_observation {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (h z : Vec) :
    (weights θ u v h) ⬝ᵥ places θ u v z=((h ⬝ᵥ z:ℤ):ℝ) := by
  rw [places,Matrix.dotProduct_mulVec,emb,Matrix.vecMul_transpose,recover σ]
  simp [lift,dotProduct]

theorem axial_observation {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (h : Vec) :
    weights θ u v h 0*((θ-u)^2+v^2)=along (fun i => (h i:ℚ)) u v := by
  let d := axis u v
  have ax : (emb θ u v).mulVec d = ![(θ-u)^2+v^2,0,0] := by
    ext i; fin_cases i <;> simp [emb,d,rows,axis,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have val := Matrix.dotProduct_mulVec (weights θ u v h) (emb θ u v) d
  rw [ax,emb,Matrix.vecMul_transpose,recover σ] at val
  simpa [along,lift,dotProduct,Fin.sum_univ_three,d] using val

theorem weight_bound {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (h : Vec) (size : ∀ i,|h i|≤H) :
    ∀ i,|weights θ u v h i|≤rowCap H := by
  let M := rows θ u v
  let w := weights θ u v h
  have eq : M.cramer (lift h)=M.det • w := by
    rw [←recover σ h,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  have upper (i j) : |M i j|≤basisCap H := power_entries σ H ha hb hc j i
  have num (i) : |lift h i|≤basisCap H := by
    have hi : |(h i:ℝ)|≤(H:ℝ) := by exact_mod_cast size i
    apply hi.trans; unfold basisCap; nlinarith [Nat.cast_nonneg (α:=ℝ) H,sq_nonneg (H:ℝ)]
  intro i
  have co : |M.cramer (lift h) i|≤6*(basisCap H)^3 := by
    rw [Matrix.cramer_apply]; apply real_det_bound _ _ (by unfold basisCap; positivity)
    intro j k; rw [Matrix.updateCol_apply]; split
    · exact num _
    · exact upper _ _
  rw [eq] at co
  change |M.det*w i|≤_ at co
  have half : 1/2≤M.det := lower_det σ
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤M.det)] at co
  change |w i|≤12*(basisCap H)^3
  nlinarith only [co,mul_le_mul_of_nonneg_right half (abs_nonneg (w i))]

private theorem half_grid (z : ℤ) : (1/2:ℝ)≤|1/2-(z:ℝ)| := by
  rcases le_or_gt z 0 with h|h
  · have x : (z:ℝ)≤0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0≤1/2-(z:ℝ))]; linarith
  · have x : 1≤(z:ℝ) := by exact_mod_cast (show 1≤z by omega)
    rw [abs_of_nonpos (by linarith : 1/2-(z:ℝ)≤0)]; linarith

/-- A nonzero axial coefficient in an integral observation has a uniform
polynomial reciprocal bound. Testing a target halfway between lattice
values gives this conclusion directly from the translated cylinder. -/
theorem slope_gap {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (h : Vec) (size : ∀ i,|h i|≤H)
    (nz : weights θ u v h 0≠0) : 1≤|weights θ u v h 0| *gapDen H := by
  let w := weights θ u v h
  let D := cylinderCap H
  let W := rowCap H
  let t := dualScale H
  have dp : 0<D := by dsimp [D,cylinderCap]; positivity
  have wp : 0<W := by dsimp [W,rowCap,basisCap]; positivity
  have tp : 0<t := by change 0<8*D*(W+1); positivity
  let target : Triple := ![(1/2)/w 0,0,0]
  obtain ⟨z,ok⟩ := coset_box σ H ha hb hc 1 (by simp) 0 target t tp
  have box (i) : |target i-places θ u v z i|≤radii D t i := by
    simpa [D,cylinderCap] using ok i
  have targetVal : w ⬝ᵥ target=1/2 := by
    simp [dotProduct,Fin.sum_univ_three,target]; field_simp [show w 0≠0 from nz]; ring
  have low : 1/2≤|w ⬝ᵥ (target-places θ u v z)| := by
    rw [dotProduct_sub,targetVal,show w ⬝ᵥ places θ u v z=_ from integral_observation σ h z]
    exact half_grid _
  have term (i : Fin 3) : |w i*(target-places θ u v z) i|≤|w i| *radii D t i := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (box i) (abs_nonneg _)
  have total := Finset.abs_sum_le_sum_abs (fun i => w i*(target-places θ u v z) i) Finset.univ
  have sum := (low.trans total).trans (Finset.sum_le_sum (fun i _ => term i))
  simp only [Fin.sum_univ_three,radii,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Matrix.cons_val_two] at sum
  have small := weight_bound σ H ha hb hc h size
  have at1 := mul_le_mul_of_nonneg_right (small 1) (div_nonneg dp.le tp.le)
  have at2 := mul_le_mul_of_nonneg_right (small 2) (div_nonneg dp.le tp.le)
  have error : W*(D/t)≤1/8 := by
    rw [←mul_div_assoc,div_le_iff₀ tp]; change W*D≤1/8*(8*D*(W+1)); linarith only [dp]
  change |w 1| *(D/t)≤W*(D/t) at at1
  change |w 2| *(D/t)≤W*(D/t) at at2
  change 1/2≤|w 0| *(D*t^2)+|w 1| *(D/t)+|w 2| *(D/t) at sum
  change 1≤|w 0| *(4*D*t^2)
  linarith only [sum,at1.trans error,at2.trans error]
def precision (H : ℕ) := 4*((H:ℝ)+1)*(gapDen H+1)
def start (H : ℕ) := 2*gapDen H*(2*rowCap H+2*(H:ℝ)+1)
def placeRadius (H : ℕ) (A : Mat) :=
  let C := cylinderCap H*|(A.det:ℝ)|
  start H + 2*C*(C*precision H)^2+1
def coordinateCap (H : ℕ) (A : Mat) := 12*(max (basisCap H) (placeRadius H A))^3

private theorem neg_weight {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (h : Vec) (small : ∀ i,|h i|≤H)
    (neg : along (fun i => (h i:ℚ)) u v<0) :
    weights θ u v h 0≤ -(1/gapDen H) := by
  have pos : 0<(θ-u)^2+v^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos σ.pos)
  have sign := neg_of_mul_neg_left ((axial_observation σ h).trans_lt neg) pos.le
  have gap := slope_gap σ H ha hb hc h small sign.ne
  rw [abs_of_neg sign] at gap
  have gp : 0<gapDen H := by unfold gapDen dualScale cylinderCap rowCap basisCap; positivity
  linarith only [(div_le_iff₀ gp).mpr gap]

/-- On a translated norm chart with a negative integral linear drift, every
threshold has an ordinary short point. Each nonconstant integral inequality
must contain the positive real axis strictly. The upper bound is uniform in
the number of facets. All field, row, objective and threshold heights are
inputs; the offset is unrestricted in order coordinates. -/
theorem negative_drift {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (H : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (A : Mat) (det : A.det≠0) (off h : Vec)
    (hSize : ∀ i,|h i|≤H) (neg : along (fun i => (h i:ℚ)) u v<0)
    (P : List (Vec × ℤ)) (rows : ∀ r∈P,(∀ i,|r.1 i|≤H) ∧ |r.2|≤H ∧
      (along (fun i => (r.1 i:ℚ)) u v<0 ∨ (r.1=0 ∧ 0≤r.2)))
    (κ q T : ℝ) (kp : 0≤κ) (ks : κ≤H) (qc : q≤H) (tc : -(H:ℝ)≤T) :
    ∃ y : Vec, let z := off+A.mulVec y
      (∀ r∈P,r.1 ⬝ᵥ z≤r.2) ∧ κ*((orderNorm a b c).val z:ℝ)+(h ⬝ᵥ z:ℤ)+q≤T ∧
      ∀ i,|(z i:ℝ)|≤coordinateCap H A := by
  let G := gapDen H
  let W := rowCap H
  let J := precision H
  let S := start H
  let C := cylinderCap H*|(A.det:ℝ)|
  have gp : 0<G := by dsimp [G,gapDen,dualScale,cylinderCap,rowCap,basisCap]; positivity
  have wp : 0<W := by dsimp [W,rowCap,basisCap]; positivity
  have cp : 0<C := by
    have dd : (A.det:ℝ)≠0 := by exact_mod_cast det
    dsimp [C,cylinderCap]; positivity
  have jp : 1≤J := by change 1≤4*((H:ℝ)+1)*(G+1); nlinarith only [gp,Nat.cast_nonneg (α:=ℝ) H,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) gp.le]
  have jp0 : 0<J := by linarith
  have sp : 0≤S := by change 0≤2*G*(2*W+2*(H:ℝ)+1); positivity
  let U := C*(C*J)^2
  let target : Triple := ![S+U,0,0]
  obtain ⟨y,box⟩ := coset_box σ H ha hb hc A det off target (C*J) (mul_pos cp jp0)
  let z := off+A.mulVec y
  let e := places θ u v z
  have limits (i) : |target i-e i|≤radii C (C*J) i := by
    simpa [C,cylinderCap,mul_right_comm,mul_assoc,mul_left_comm] using box i
  have lx : |S+U-e 0|≤U := limits 0
  have se : S≤e 0 := by linarith only [(abs_le.mp lx).2]
  have he : 0≤e 0 := sp.trans se
  have bar (i : Fin 3) (i0 : i≠0) : |e i|≤1/J := by
    have id : C/(C*J)=1/J := by field_simp
    fin_cases i
    · exact (i0 rfl).elim
    · simpa [target,radii,id] using limits 1
    · simpa [target,radii,id] using limits 2
  have t1 := bar 1 (by decide)
  have t2 := bar 2 (by decide)
  have one : 1/J≤1 := (div_le_iff₀ jp0).mpr (by linarith)
  have tail (l : Vec) (ls : ∀ i,|l i|≤H) (ln : along (fun i => (l i:ℚ)) u v<0) :
      ((l ⬝ᵥ z:ℤ):ℝ)≤ -(e 0/G)+2*W := by
    let w := weights θ u v l
    have obs : w 0*e 0+w 1*e 1+w 2*e 2=((l ⬝ᵥ z:ℤ):ℝ) := by
      conv_rhs => rw [←integral_observation σ l z]
      simp [w,e,dotProduct,Fin.sum_univ_three]
    have major (i : Fin 3) (h1 : |e i|≤1) : w i*e i≤W := by
      apply (le_abs_self _).trans; rw [abs_mul]
      simpa using mul_le_mul (weight_bound σ H ha hb hc l ls i) h1 (abs_nonneg _) wp.le
    have bound : w 0*e 0≤ -(1/G)*e 0 := mul_le_mul_of_nonneg_right (neg_weight σ H ha hb hc l ls ln) he
    rw [show -(1/G)*e 0 = -(e 0/G) by ring] at bound
    rw [←obs]; linarith only [bound,major 1 (t1.trans one),major 2 (t2.trans one)]
  have achieved : 2*W+2*(H:ℝ)+1 ≤ e 0/(2*G) := by
    rw [le_div_iff₀ (by positivity : 0<2*G)]
    change 2*G*(2*W+2*(H:ℝ)+1)≤e 0 at se
    linarith only [se]
  have half : e 0/(2*G) = (e 0/G)/2 := by ring
  rw [half] at achieved
  refine ⟨y,?_,?_,?_⟩
  · intro r hr
    obtain ⟨hs,rhs,hn|⟨zero,ok⟩⟩ := rows r hr
    · have h := tail r.1 hs hn
      have low : -(H:ℝ)≤(r.2:ℝ) := by exact_mod_cast (abs_le.mp rhs).1
      change r.1 ⬝ᵥ z≤r.2
      exact_mod_cast (show ((r.1 ⬝ᵥ z:ℤ):ℝ)≤(r.2:ℝ) by linarith only [h,low,achieved,wp,Nat.cast_nonneg (α:=ℝ) H])
    · simpa [zero] using ok
  · have identity : ((orderNorm a b c).val z:ℝ)=e 0*(e 1^2+e 2^2) := by
      rw [norm_formula σ, CubicOrderBalance.coordinate]
      simp [e,places_eq,CubicMinkowskiBalance.imagSq,CubicNormNormalization.realPart,imagPart]
    have sq (x : ℝ) (small : |x|≤1/J) : x^2≤1/J := by
      calc x^2 = |x| *|x| := by rw [←sq_abs]; ring
           _ ≤ 1/J*1 := mul_le_mul small (small.trans one) (abs_nonneg _) (by positivity)
           _ = _ := mul_one _
    have ssum : e 1^2+e 2^2≤2/J := by
      rw [show 2/J=1/J+1/J by ring]; exact add_le_add (sq _ t1) (sq _ t2)
    have num : (2*κ)*G≤J/2 := by
      change (2*κ)*G≤4*((H:ℝ)+1)*(G+1)/2
      nlinarith only [mul_le_mul_of_nonneg_right ks gp.le,gp,Nat.cast_nonneg (α:=ℝ) H]
    have frac : κ*(2/J)≤1/(2*G) := by
      apply (le_div_iff₀ (by positivity : 0<2*G)).mpr
      rw [show κ*(2/J)*(2*G)=((2*κ)*(2*G))/J by ring]
      rw [div_le_iff₀ jp0]; linarith only [num]
    have cn := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ssum kp).trans frac) he
    have lin := tail h hSize neg
    change κ*((orderNorm a b c).val z:ℝ)+((h ⬝ᵥ z:ℤ):ℝ)+q≤T
    rw [identity]
    rw [show 1/(2*G)*e 0=(e 0/G)/2 by ring] at cn
    linarith only [cn,lin,achieved,qc,tc]
  · let R := placeRadius H A
    have ur : 0≤U := by dsimp [U]; positivity
    have R1 : 1≤R := by change 1≤S+2*C*(C*J)^2+1; nlinarith only [sp,mul_nonneg cp.le (sq_nonneg (C*J))]
    have h0 : |e 0|≤R := by
      rw [abs_of_nonneg he]; change _≤S+2*C*(C*J)^2+1; change |S+C*(C*J)^2-e 0|≤C*(C*J)^2 at lx
      linarith only [(abs_le.mp lx).1]
    have h1 := (t1.trans one).trans R1
    have h2 := (t2.trans one).trans R1
    rw [show e= ![realValue θ z,CubicNormNormalization.realPart u v z,imagPart u v z] from places_eq ..] at h0 h1 h2
    have bd := inverse_height σ z ((H:ℝ)+1) R (by linarith [Nat.cast_nonneg (α:=ℝ) H])
    have sz (j : ℤ) (hj : |j|≤H) : |(j:ℝ)|≤(H:ℝ)+1 := (by exact_mod_cast hj : |(j:ℝ)|≤(H:ℝ)).trans (by linarith)
    exact bd (sz _ ha) (sz _ hb) (sz _ hc) h0 h1 h2

private structure Mag (K : ℝ) (e : ℕ) (x : ℝ) : Prop where
  nonneg : 0≤x
  upper : x≤K^e

private theorem Mag.times {K x y : ℝ} {i j : ℕ} (h : Mag K i x) (g : Mag K j y) :
    Mag K (i+j) (x*y) := by
  refine ⟨mul_nonneg h.nonneg g.nonneg,?_⟩
  rw [pow_add]; exact mul_le_mul h.upper g.upper g.nonneg (h.nonneg.trans h.upper)
private theorem Mag.power {K x : ℝ} {i : ℕ} (h : Mag K i x) (n : ℕ) :
    Mag K (i*n) (x^n) := by
  refine ⟨pow_nonneg h.nonneg _,?_⟩
  rw [pow_mul]; exact pow_le_pow_left₀ h.nonneg h.upper _
private theorem Mag.sup {K x y : ℝ} {i j : ℕ} (k : 1≤K) (h : Mag K i x) (g : Mag K j y) :
    Mag K (max i j) (max x y) :=
  ⟨h.nonneg.trans (le_max_left ..),max_le
    (h.upper.trans (pow_le_pow_right₀ k (le_max_left ..))) (g.upper.trans (pow_le_pow_right₀ k (le_max_right ..)))⟩
private theorem Mag.plus {K x y : ℝ} {i j : ℕ} (k : 2≤K) (h : Mag K i x) (g : Mag K j y) :
    Mag K (max i j+1) (x+y) := by
  have bound := (Mag.sup (by linarith : 1≤K) h g).upper
  have pos : 0≤K^(max i j) := pow_nonneg (by linarith) _
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  rw [pow_succ]; linarith only [(le_max_left x y).trans bound,(le_max_right x y).trans bound,
    mul_le_mul_of_nonneg_left k pos]

private def parameterCap (H : ℕ) (A : Mat) : ℝ :=
  6*(max (H:ℝ) (coordinateCap H A+H))^3

/-- Pull a bounded power-basis representative back to its actual integer
chart coordinates using a nonzero integral determinant. -/
theorem parameters {H : ℕ} (A : Mat) (det : A.det≠0) (off y : Vec)
    (ha : ∀ i j,|A i j|≤H) (hoff : ∀ i,|off i|≤H)
    (hz : ∀ i,|((off+A.mulVec y) i:ℝ)|≤coordinateCap H A) :
    ∀ i,|(y i:ℝ)|≤parameterCap H A := by
  let M := asReal A
  have determinant_eq : M.det=(A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have dlo : 1≤|M.det| := by rw [determinant_eq]; exact_mod_cast Int.one_le_abs det
  have right (i) : |M.mulVec (lift y) i|≤coordinateCap H A+H := by
    rw [←lift_mul]
    have ham : |(off i:ℝ)|≤(H:ℝ) := by exact_mod_cast hoff i
    have q := abs_sub (((off+A.mulVec y) i:ℤ):ℝ) (off i:ℝ)
    simp only [Pi.add_apply,Int.cast_add,add_sub_cancel_left] at q
    apply q.trans; exact add_le_add (by simpa only [Pi.add_apply, Int.cast_add] using hz i) ham
  have eq : M.cramer (M.mulVec (lift y))=M.det • lift y := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  intro i
  have co : |M.cramer (M.mulVec (lift y)) i|≤parameterCap H A := by
    rw [Matrix.cramer_apply]
    apply real_det_bound _ _ ((Nat.cast_nonneg (α:=ℝ) H).trans (le_max_left ..))
    intro j l; rw [Matrix.updateCol_apply]; split
    · exact (right _).trans (le_max_right ..)
    · exact (show |(A j l:ℝ)|≤(H:ℝ) by exact_mod_cast ha j l).trans (le_max_left ..)
  rw [eq] at co; change |M.det*(y i:ℝ)|≤parameterCap H A at co; rw [abs_mul] at co
  exact le_trans (by simpa using mul_le_mul_of_nonneg_right dlo (abs_nonneg (y i:ℝ))) co

theorem binary_cap (S : ℕ) (A : Mat) (asize : ∀ i j,|A i j|≤(2:ℤ)^S) :
    parameterCap (2^S) A≤(2:ℝ)^(970*(S+12)) := by
  let H := 2^S
  let K : ℝ := 2^(S+12)
  have h1 : 1≤(2:ℝ)^S := one_le_pow₀ (by norm_num)
  have large : (4096:ℝ)≤K := by dsimp [K]; rw [pow_add]; norm_num; linarith
  have hi : (H:ℝ)=(2:ℝ)^S := by simp [H]
  have hk : 2≤K := by linarith
  have k1 : 1≤K := by linarith
  have const (x : ℕ) (le : x≤4096) : Mag K 1 (x:ℝ) := by
    refine ⟨Nat.cast_nonneg _,?_⟩; rw [pow_one]; exact (by exact_mod_cast le : (x:ℝ)≤4096).trans large
  have hh : Mag K 1 (H:ℝ) := by
    refine ⟨Nat.cast_nonneg _,?_⟩; rw [pow_one,hi]; dsimp [K]; rw [pow_add]; norm_num
  have succ : Mag K 1 ((H:ℝ)+1) := by
    refine ⟨by positivity,?_⟩; rw [pow_one,hi]; dsimp [K]; rw [pow_add]; norm_num; linarith
  have bh : Mag K 3 (basisCap H) := (const 128 (by decide)).times (succ.power 2)
  have wb : Mag K 10 (rowCap H) := (const 12 (by decide)).times (bh.power 3)
  have cb : Mag K 4 (cylinderCap H) := (const 3072 (by decide)).times (succ.power 3)
  have unit : Mag K 1 (1:ℝ) := by simpa using const 1 (by decide)
  have ws := Mag.plus hk wb unit
  have db : Mag K 16 (dualScale H) := ((const 8 (by decide)).times cb).times ws
  have gb : Mag K 37 (gapDen H) := ((const 4 (by decide)).times cb).times (db.power 2)
  have jb : Mag K 40 (precision H) := ((const 4 (by decide)).times succ).times (Mag.plus hk gb unit)
  have two := const 2 (by decide)
  have sb : Mag K 51 (start H) := (two.times gb).times
    (Mag.plus hk (Mag.plus hk (two.times wb) (two.times hh)) unit)
  have det := CubicTranslationHeight.det_bound A (show 0≤(2:ℤ)^S by positivity) asize
  have dh : Mag K 4 |(A.det:ℝ)| := by
    refine ⟨abs_nonneg _,?_⟩
    apply le_trans _ ((const 6 (by decide)).times (hh.power 3)).upper
    exact_mod_cast det
  have ch := cb.times dh
  have rh : Mag K 107 (placeRadius H A) := Mag.plus hk
    (Mag.plus hk sb ((two.times ch).times ((ch.times jb).power 2))) unit
  have zh : Mag K 322 (coordinateCap H A) := (const 12 (by decide)).times ((Mag.sup k1 bh rh).power 3)
  have fin : Mag K 970 (parameterCap H A) := (const 6 (by decide)).times
    ((Mag.sup k1 hh (Mag.plus hk zh hh)).power 3)
  refine fin.upper.trans_eq ?_
  dsimp [K]; rw [←pow_mul,Nat.mul_comm]

/-- The negative-drift branch supplies the actual Type A chart parameters
with linear bit length in the binary height of its integral norm chart. -/
theorem short_parameters {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (S : ℕ) (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (A : Mat) (det : A.det≠0) (asize : ∀ i j,|A i j|≤(2:ℤ)^S) (off h : Vec)
    (offSize : ∀ i,|off i|≤(2:ℤ)^S) (hSize : ∀ i,|h i|≤(2:ℤ)^S)
    (neg : along (fun i => (h i:ℚ)) u v<0)
    (P : List (Vec × ℤ)) (rows : ∀ r∈P,(∀ i,|r.1 i|≤(2:ℤ)^S) ∧ |r.2|≤(2:ℤ)^S ∧
      (along (fun i => (r.1 i:ℚ)) u v<0 ∨ (r.1=0 ∧ 0≤r.2)))
    (κ q T : ℝ) (kp : 0≤κ) (ks : κ≤(2:ℝ)^S) (qc : q≤(2:ℝ)^S) (tc : -(2:ℝ)^S≤T) :
    ∃ y : Vec, let z := off+A.mulVec y
      (∀ r∈P,r.1 ⬝ᵥ z≤r.2) ∧ κ*((orderNorm a b c).val z:ℝ)+(h ⬝ᵥ z:ℤ)+q≤T ∧
      ∀ i,(y i).natAbs.size≤970*(S+12)+1 := by
  obtain ⟨y,feas,yes,height⟩ := negative_drift σ (2^S) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) A det off h (by exact_mod_cast hSize) neg P (by exact_mod_cast rows)
    κ q T kp (by exact_mod_cast ks) (by exact_mod_cast qc) (by exact_mod_cast tc)
  have part := parameters A det off y (by exact_mod_cast asize) (by exact_mod_cast offSize) height
  refine ⟨y,feas,yes,fun i => Nat.size_le.mpr ?_⟩
  have le := (part i).trans (binary_cap S A asize)
  have ni : (y i).natAbs≤2^(970*(S+12)) := by
    have z : |y i|≤(2:ℤ)^(970*(S+12)) := by exact_mod_cast le
    rw [←Int.natCast_natAbs] at z; exact_mod_cast z
  exact ni.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end
end CubicIntegralDrift
