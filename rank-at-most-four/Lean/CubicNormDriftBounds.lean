import CubicIntegralDrift

namespace CubicNormDriftBounds
open CubicNormCertificates CubicCertificateLattice CubicOrderBalance CubicCertificateBounds
open CubicNormNormalization CubicCylinderReturn CubicPrincipalStates CubicNormPolyhedron
open CubicIntegralDrift CubicDenseCertificates
open scoped Matrix

def embeddingCap (H : ℕ) : ℝ := 1+3*basisCap H*(H:ℝ)
def axisCap (H : ℕ) : ℝ := 1+gapDen H*(2*(H:ℝ)+(rowCap H)^2)
def parameterCap (H : ℕ) : ℝ := 2*(embeddingCap H)^2*(axisCap H+embeddingCap H)

theorem embedding_bound {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (z : Vec) (small : ∀ i,|z i|≤H) (i : Fin 3) :
    |places θ u v z i|≤embeddingCap H := by
  have bh : 0≤basisCap H := by unfold basisCap; positivity
  have term (j) : |emb θ u v i j*lift z j|≤basisCap H*H := by
    rw [abs_mul]; exact mul_le_mul (power_entries σ H ha hb hc i j) (by exact_mod_cast small j : |(z j:ℝ)|≤(H:ℝ)) (abs_nonneg _) bh
  change |∑ j,emb θ u v i j*lift z j|≤_
  apply (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j)
  simp only [Fin.sum_univ_three] at sum ⊢; unfold embeddingCap; linarith only [sum]

theorem real_gap {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (z : Vec) (small : ∀ i,|z i|≤H)
    (pos : 0<realValue θ z) : 1≤realValue θ z*(2*embeddingCap H^2) := by
  have nz : z≠0 := by rintro rfl; simp [realValue] at pos
  have lo := norm_lower σ z nz
  rw [coordinate] at lo; change 1≤|realValue θ z| *(CubicNormNormalization.realPart u v z^2+imagPart u v z^2) at lo
  rw [abs_of_pos pos] at lo
  have bound := embedding_bound σ H ha hb hc z small
  have x := pow_le_pow_left₀ (abs_nonneg _) (bound 1) 2
  have y := pow_le_pow_left₀ (abs_nonneg _) (bound 2) 2
  rw [sq_abs,places_eq] at x y
  exact lo.trans (mul_le_mul_of_nonneg_left (by change CubicNormNormalization.realPart u v z^2≤_ at x; change imagPart u v z^2≤_ at y; linarith only [x,y]) pos.le)

private theorem real_sum (θ : ℝ) (A : Mat) (off y : Vec) :
    realValue θ (off+A.mulVec y)=realValue θ off+∑ j,realValue θ (A.transpose j)*(y j:ℝ) := by
  simp [realValue,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring

/-- Positive real columns control every nonnegative chart coordinate as soon
as the real embedding is bounded above. This also covers negative norm. -/
theorem small_at_height {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v) (H : ℕ)
    (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (A : Mat) (off y : Vec)
    (hA : ∀ i j,|A i j|≤H) (ho : ∀ i,|off i|≤H) (plus : ∀ j,0<realValue θ (A.transpose j))
    (yn : ∀ i,0≤y i) (R : ℝ) (bound : realValue θ (off+A.mulVec y)≤R) :
    ∀ i,(y i:ℝ)≤2*(embeddingCap H)^2*(R+embeddingCap H) := by
  have eo := embedding_bound σ H ha hb hc off ho 0
  rw [places_eq] at eo; change |realValue θ off|≤embeddingCap H at eo
  rw [real_sum] at bound
  have non (j) : 0≤realValue θ (A.transpose j)*(y j:ℝ) := mul_nonneg (plus _).le (by exact_mod_cast yn j)
  intro i
  have yi : 0≤(y i:ℝ) := by exact_mod_cast yn i
  have sum := Finset.single_le_sum (fun j _ => non j) (Finset.mem_univ i)
  have si : realValue θ (A.transpose i)*(y i:ℝ)≤R+embeddingCap H := by linarith only [sum,bound,(abs_le.mp eo).1]
  have lo := real_gap σ H ha hb hc (A.transpose i) (fun j => hA j i) (plus i)
  have m := mul_le_mul_of_nonneg_right lo yi
  have u := mul_le_mul_of_nonneg_left si (show 0≤2*(embeddingCap H)^2 by positivity)
  linarith only [m,u]

theorem positive_drift {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (H : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (A : Mat) (off h y : Vec)
    (hA : ∀ i j,|A i j|≤H) (ho : ∀ i,|off i|≤H) (hs : ∀ i,|h i|≤H)
    (plus : ∀ j,0<realValue θ (A.transpose j)) (yn : ∀ i,0≤y i)
    (pos : 0<along (fun i => (h i:ℚ)) u v)
    (κ q T : ℝ) (kp : 1≤κ) (qh : -(H:ℝ)≤q) (th : T≤H)
    (sub : let z := off+A.mulVec y; κ*((orderNorm a b c).val z:ℝ)+(h ⬝ᵥ z:ℤ)+q≤T) :
    ∀ i,(y i:ℝ)≤parameterCap H := by
  let z := off+A.mulVec y
  let e := places θ u v z
  let w := weights θ u v h
  let W := rowCap H
  let G := gapDen H
  have id0 : e 0=realValue θ z := by rw [show e=_ from places_eq θ u v z]; rfl
  have gp : 0<G := by dsimp [G,gapDen,dualScale,cylinderCap,rowCap,basisCap]; positivity
  have dpos : 0<(θ-u)^2+v^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos σ.pos)
  have wp : 0<w 0 := pos_of_mul_pos_left ((axial_observation σ h).symm ▸ pos) dpos.le
  have gap := slope_gap σ H ha hb hc h hs wp.ne'
  change 1≤|w 0| *G at gap; rw [abs_of_pos wp] at gap
  have high : realValue θ z≤axisCap H := by
    change realValue θ z≤1+G*(2*(H:ℝ)+W^2); rw [←id0]
    by_cases small : e 0<1
    · linarith only [small,mul_nonneg gp.le (show 0≤2*(H:ℝ)+W^2 by positivity)]
    have e1 : 1≤e 0 := le_of_not_gt small
    have normid : ((orderNorm a b c).val z:ℝ)=e 0*(e 1^2+e 2^2) := by
      rw [norm_formula σ,coordinate]; simp [e,places_eq,CubicMinkowskiBalance.imagSq,CubicNormNormalization.realPart,imagPart]
    have obs : w 0*e 0+w 1*e 1+w 2*e 2=((h ⬝ᵥ z:ℤ):ℝ) := by
      conv_rhs => rw [←integral_observation σ h z]
      simp [w,e,dotProduct,Fin.sum_univ_three]
    change κ*((orderNorm a b c).val z:ℝ)+((h ⬝ᵥ z:ℤ):ℝ)+q≤T at sub
    rw [normid,←obs] at sub
    have joint : 1≤κ*e 0 := one_le_mul_of_one_le_of_one_le kp e1
    have lead := mul_le_mul_of_nonneg_right joint (add_nonneg (sq_nonneg (e 1)) (sq_nonneg (e 2)))
    have sq (i : Fin 3) : (w i)^2≤W^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (weight_bound σ H ha hb hc h hs i) 2
    have bounded : w 0*e 0≤2*(H:ℝ)+W^2 := by
      nlinarith only [sub,lead,sq 1,sq 2,sq_nonneg (2*e 1+w 1),sq_nonneg (2*e 2+w 2),sq_nonneg W,qh,th]
    linarith only [mul_le_mul_of_nonneg_right gap (zero_le_one.trans e1),mul_le_mul_of_nonneg_left bounded gp.le]
  exact small_at_height σ H ha hb hc A off y hA ho plus yn _ high

/-- A nonpositive norm also gives short orthant parameters. -/
theorem nonpositive_norm {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (H : ℕ) (ha : |a|≤H) (hb : |b|≤H) (hc : |c|≤H) (A : Mat) (off y : Vec)
    (hA : ∀ i j,|A i j|≤H) (ho : ∀ i,|off i|≤H)
    (plus : ∀ j,0<realValue θ (A.transpose j)) (yn : ∀ i,0≤y i)
    (low : (orderNorm a b c).val (off+A.mulVec y)≤0) :
    ∀ i,(y i:ℝ)≤parameterCap H := by
  let z := off+A.mulVec y
  have neg : realValue θ z≤0 := by
    by_contra! pos
    have nz : z≠0 := by rintro eq; rw [eq] at pos; simp [realValue] at pos
    have lo := norm_lower σ z nz
    have eq0 : CubicMinkowskiBalance.coords (powerBasis θ u v σ.pos) z 0=realValue θ z := by rw [coordinate]; rfl
    rw [eq0,abs_of_pos pos,←norm_formula σ] at lo
    have negN : ((orderNorm a b c).val z:ℝ)≤0 := by exact_mod_cast low
    linarith only [lo,negN]
  have cap : 0≤axisCap H := by unfold axisCap gapDen dualScale cylinderCap rowCap basisCap; positivity
  exact small_at_height σ H ha hb hc A off y hA ho plus yn _ (neg.trans cap)

theorem binary (S : ℕ) : parameterCap (2^S)≤(2:ℝ)^(970*(S+12)) := by
  let H := 2^S
  let B := basisCap H
  let W := rowCap H
  let G := gapDen H
  let C := cylinderCap H
  let E := embeddingCap H
  let R := placeRadius H 1
  have H0 : (0:ℝ)≤H := Nat.cast_nonneg _
  have b1 : 1≤B := by dsimp [B,basisCap]; nlinarith only [H0,sq_nonneg (H:ℝ)]
  have bH : (H:ℝ)≤B := by dsimp [B,basisCap]; nlinarith only [H0,sq_nonneg (H:ℝ)]
  have b3 := one_le_pow₀ b1 (n:=3)
  have w1 : 1≤W := by change 1≤12*B^3; linarith only [b3]
  have c1 : 1≤C := by
    have o : 1≤(H:ℝ)+1 := by linarith only [H0]
    change 1≤3072*((H:ℝ)+1)^3; linarith only [one_le_pow₀ o (n:=3)]
  have u1 : 1≤dualScale H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤8) c1) (by change 1≤W+1; linarith only [w1])
  have g1 : 1≤G := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤4) c1) (one_le_pow₀ u1)
  have E0 : 0≤E := by dsimp [E,embeddingCap,basisCap]; positivity
  have ew : E≤W := by
    change 1+3*B*(H:ℝ)≤12*B^3
    nlinarith only [mul_le_mul_of_nonneg_left bH (zero_le_one.trans b1),pow_le_pow_right₀ b1 (show 2≤3 by decide),b3]
  have sr : start H≤R := by
    let k := cylinderCap H * |((1:Mat).det:ℝ)|
    have k0 : 0≤k := mul_nonneg (zero_le_one.trans c1) (abs_nonneg _)
    change start H≤start H+2*k*(k*precision H)^2+1
    linarith only [mul_nonneg k0 (sq_nonneg (k*precision H))]
  have gsum : 1≤2*W+2*(H:ℝ)+1 := by linarith only [w1,H0]
  have rG : G≤R := (show G≤start H by
    change G≤2*G*(2*W+2*(H:ℝ)+1)
    nlinarith only [mul_le_mul_of_nonneg_left gsum (zero_le_one.trans g1),g1]).trans sr
  have sumBound : 2*W+2*(H:ℝ)+1≤start H := by
    change _≤2*G*(2*W+2*(H:ℝ)+1)
    linarith only [mul_le_mul_of_nonneg_right (show 1≤2*G by linarith only [g1]) (zero_le_one.trans gsum)]
  have rW : W≤R := (show W≤2*W+2*(H:ℝ)+1 by linarith only [w1,H0]).trans (sumBound.trans sr)
  have rH : (H:ℝ)≤R := (show (H:ℝ)≤2*W+2*(H:ℝ)+1 by linarith only [w1,H0]).trans (sumBound.trans sr)
  have r1 := g1.trans rG
  have r0 := zero_le_one.trans r1
  have r2 : R≤R^2 := by simpa using pow_le_pow_right₀ r1 (show 1≤2 by decide)
  have r3 : R≤R^3 := by simpa using pow_le_pow_right₀ r1 (show 1≤3 by decide)
  have inner : 2*(H:ℝ)+W^2≤3*R^2 := by linarith only [rH.trans r2,pow_le_pow_left₀ (zero_le_one.trans w1) rW 2]
  have cap : axisCap H≤4*R^3 := by
    change 1+G*(2*(H:ℝ)+W^2)≤4*R^3
    nlinarith only [mul_le_mul rG inner (by positivity : 0≤2*(H:ℝ)+W^2) r0,one_le_pow₀ r1 (n:=3)]
  have outer : parameterCap H≤10*R^5 := by
    have left := pow_le_pow_left₀ E0 (ew.trans rW) 2
    have right : axisCap H+E≤5*R^3 := by linarith only [cap,ew.trans (rW.trans r3)]
    have nz : 0≤axisCap H+E := by dsimp [axisCap,gapDen,dualScale,cylinderCap,rowCap,basisCap]; positivity
    change 2*E^2*(axisCap H+E)≤_
    nlinarith only [mul_le_mul left right nz (sq_nonneg R)]
  have unitA : ∀ i j,|(1:Mat) i j|≤(2:ℤ)^S := by
    intro i j; simp [Matrix.one_apply]; split <;> simp [one_le_pow₀ (by decide : 1≤(2:ℤ))]
  apply outer.trans; apply le_trans _ (CubicIntegralDrift.binary_cap S 1 unitA)
  change 10*R^5≤6*(max (H:ℝ) (12*(max B R)^3+H))^3
  have middle : 12*R^3 ≤ max (H:ℝ) (12*(max B R)^3+H) := by
    apply le_trans _ (le_max_right ..); linarith only [pow_le_pow_left₀ r0 (le_max_right B R) 3,H0]
  have cube := pow_le_pow_left₀ (by positivity : 0≤12*R^3) middle 3
  nlinarith only [cube,pow_le_pow_right₀ r1 (show 5≤9 by decide),pow_nonneg r0 9]

theorem bits {S : ℕ} {y : Vec} (yn : ∀ i,0≤y i)
    (cap : ∀ i,(y i:ℝ)≤parameterCap (2^S)) : ∀ i,(y i).natAbs.size≤970*(S+12)+1 := by
  intro i; apply Nat.size_le.mpr
  have hi : (y i:ℤ)≤(2:ℤ)^(970*(S+12)) := by exact_mod_cast (cap i).trans (binary S)
  rw [←abs_of_nonneg (yn i),←Int.natCast_natAbs] at hi
  exact (by exact_mod_cast hi : (y i).natAbs≤2^(970*(S+12))).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end CubicNormDriftBounds
