import CubicNormDriftBounds
import CubicRawDriftChart
import CubicSliceRowBits

namespace CubicSignedNormThreshold
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicPrincipalStates
open CubicOrderBalance CubicNormPolyhedron CubicPolyhedra RationalProjection OneRecessionDirection
open CubicRawWitnessBudget CubicSliceRowBits CubicSmallFeasibleCells
open scoped Matrix

def chartWidth (n L S : ℕ) := S+2*L+8*(sliceWidth n L S+1)+1
def pointWidth (L U : ℕ) := L+U+970*(U+12)+4

private theorem objective_fields {n} (f : Objective n) :
    CubicClearInput.fields f=(f.map fun s => ratBits s.1).sum := by
  induction f with
  | nil => rfl
  | cons s ss ih => simp [CubicClearInput.fields,ih,ratBits]

theorem scaled_threshold {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ)
    (d : ℤ) (S : ℕ) (ds : |d|≤(2:ℤ)^S) :
    |(d:ℚ)*CubicClearInput.denom f*t|≤(2:ℚ)^(S+2*inputBits P f t) := by
  let L := inputBits P f t
  have df := CubicClearInput.denominator_bound f
  have ff : CubicClearInput.fields f≤L := by rw [objective_fields]; dsimp [L,inputBits]; omega
  have dn : (CubicClearInput.denom f:ℚ)≤(2:ℚ)^L := by exact_mod_cast df.trans (Nat.pow_le_pow_right (by decide) ff)
  have tf := (CubicRawWitnessBudget.fields P f t L (le_refl _)).2.2
  have tc : |t|≤(2:ℚ)^L := by
    have tn : |(t.num:ℚ)|≤(2:ℚ)^L := by
      have z : |t.num|≤(2:ℤ)^L := by rw [←Int.natCast_natAbs]; exact_mod_cast tf.1.le
      exact_mod_cast z
    conv_lhs => rw [←Rat.num_div_den t,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) t.den)]
    apply (div_le_iff₀ (by exact_mod_cast t.den_pos)).mpr
    exact tn.trans (by simpa using mul_le_mul_of_nonneg_left (show (1:ℚ)≤t.den by exact_mod_cast t.den_pos) (by positivity : (0:ℚ)≤2^L))
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (CubicClearInput.denom f))]
  change _≤(2:ℚ)^(S+2*L)
  rw [pow_add,two_mul,pow_add,←mul_assoc]
  exact mul_le_mul (mul_le_mul (by exact_mod_cast ds) dn (Nat.cast_nonneg _) (by positivity)) tc (abs_nonneg _) (by positivity)

def PointPass {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ) (U : ℕ) :=
  let L := inputBits P f t
  let W := pointWidth L U
  ∃ x : Point n,(∀ i,(x i).natAbs.size≤W) ∧ (CubicRawBitInput.run f P x t W).1=true ∧
    (CubicRawBitInput.run f P x t W).2≤(L+6)*CubicBitThreshold.localBudget (L+6) W

/-- Every soluble normalized affine norm-plus-linear chart has a raw Type A
point or an accepted restricted Type B chain. The field and chart data have
width S. The transformed row widths are derived from the original inequalities.
The initial threshold point may have arbitrarily large coordinates. -/
theorem complete {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank4 : rank P≤4)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off h : Vec) (det : A.det≠0) (d gain bias : ℤ) (dp : 0<d) (gp : 0<gain) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (sa : ∀ i j,|A i j|≤(2:ℤ)^S) (soff : ∀ i,|off i|≤(2:ℤ)^S) (sh : ∀ i,|h i|≤(2:ℤ)^S)
    (sp : ∀ i,|p i|≤(2:ℤ)^S) (sb : ∀ i j,|B i j|≤(2:ℤ)^S)
    (sd : |d|≤(2:ℤ)^S) (sg : |gain|≤(2:ℤ)^S) (sbi : |bias|≤(2:ℤ)^S)
    (columns : ∀ j,0<realValue θ (A.transpose j)) (faces : Faces (sliceRows A off p B P) u v)
    (identity : ∀ y : Vec,let z := off+A.mulVec y
      (d:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y)=
        (gain:ℚ)*((orderNorm a b c).val z:ℚ)+(h ⬝ᵥ z:ℤ)+bias)
    (yes : ∃ y : Vec,(∀ i,0≤y i) ∧ inPoly P (rational (p+B.mulVec y)) ∧ evaluate f (p+B.mulVec y)≤t) :
    let U := chartWidth n (inputBits P f t) S
    PointPass P f t U ∨ ∃ T k : ℤ,0<T ∧ T≤(2:ℤ)^(U+1) ∧ |k|≤4*(2:ℤ)^(U+1)+1 ∧
      ∃ w : Word (U+1),rawTest P f t p B a b c k A off d gain bias T (U+1) w=true := by
  let L := inputBits P f t
  let U := chartWidth n L S
  let mult : ℚ := (d:ℚ)*CubicClearInput.denom f
  let T := mult*t
  let rs := sliceRows A off p B P
  have su : S≤U := by dsimp [U,chartWidth]; omega
  have pgrow (z : ℤ) (h : |z|≤(2:ℤ)^S) : |z|≤(2:ℤ)^U := h.trans (pow_le_pow_right₀ (by decide) su)
  have tSize : |T|≤(2:ℚ)^U := (scaled_threshold P f t d S sd).trans (pow_le_pow_right₀ (by norm_num) (by dsimp [U,L,chartWidth]; omega))
  have tR : |(T:ℝ)|≤(2:ℝ)^U := by exact_mod_cast tSize
  have scalePos : 0 < mult := mul_pos (by exact_mod_cast dp) (by exact_mod_cast CubicClearInput.denominator_pos f)
  have sublevel (y : Vec) :
      (gain:ℝ)*((orderNorm a b c).val (off+A.mulVec y):ℝ)+(h ⬝ᵥ (off+A.mulVec y):ℤ)+bias≤(T:ℝ) ↔
        evaluate f (p+B.mulVec y)≤t := by
    have eq := identity y
    change mult*evaluate f (p+B.mulVec y)=_ at eq
    have rat := show (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec y):ℚ)+(h ⬝ᵥ (off+A.mulVec y):ℤ)+bias≤T ↔
        evaluate f (p+B.mulVec y)≤t by rw [←eq]; exact mul_le_mul_iff_of_pos_left scalePos
    exact_mod_cast rat
  have Apoint (y : Vec) (feas : inPoly P (rational (p+B.mulVec y))) (val : evaluate f (p+B.mulVec y)≤t)
      (bits : ∀ i,(y i).natAbs.size≤970*(U+12)+1) : PointPass P f t U := by
    let W := pointWidth L U
    have fit (i) : ((p+B.mulVec y) i).natAbs.size≤W := by
      apply (CubicRawDriftChart.ambient_size p B y S _ sp sb bits i).trans
      change S+(970*(U+12)+1)+3≤L+U+970*(U+12)+4; omega
    obtain ⟨test,cost⟩ := gates P f t (p+B.mulVec y) W rank4 (by dsimp [W,L,pointWidth]; omega) (fun i => Nat.size_le.mp (fit i))
    exact ⟨_,fit,test.mpr ⟨feas,val⟩,cost⟩
  have ra := pgrow _ ha
  have rb := pgrow _ hb
  have rc := pgrow _ hc
  have rA (i j) := pgrow _ (sa i j)
  have ro (i) := pgrow _ (soff i)
  have rh (i) := pgrow _ (sh i)
  have gainMax : (gain:ℝ)≤(2:ℝ)^U := by exact_mod_cast (abs_le.mp (pgrow _ sg)).2
  have biasMax : |(bias:ℝ)|≤(2:ℝ)^U := by exact_mod_cast pgrow _ sbi
  obtain ⟨y,yn,inside,hit⟩ := yes
  let z := off+A.mulVec y
  let nrm := (orderNorm a b c).val z
  rcases lt_trichotomy (along (fun i => (h i:ℚ)) u v) 0 with neg|zero|pos
  · left
    have wrows := slice_width P p B A off det S L (raw_rows P f t) sp sb sa soff
    obtain ⟨q,ok,bound,size⟩ := CubicIntegralDrift.short_parameters σ U ra rb rc A det rA off h ro rh neg (rs.map CubicRawDriftChart.clearRow)
      (by intro r hr; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
          have wd := payload_le _ _ (wrows j hj)
          obtain ⟨a1,a2⟩ := CubicRawDriftChart.row_size j U (by dsimp [U,chartWidth]; omega)
          exact ⟨a1,a2,CubicRawDriftChart.row_faces _ _ _ (faces _ hj)⟩)
      gain bias (T:ℝ) (by exact_mod_cast gp.le) gainMax (abs_le.mp biasMax).2 (abs_le.mp tR).1
    apply Apoint q _ ((sublevel q).mp bound) size
    apply (slice_spec A off p B P det q).mp
    exact fun j hj => (CubicRawDriftChart.row_iff j _).mp (ok _ (List.mem_map_of_mem (f:=CubicRawDriftChart.clearRow) hj))
  · have hz : h=0 := by
      have hz := axis_independent σ (fun i => (h i:ℚ)) zero
      ext i; have hi := congrFun hz i; change (h i:ℚ)=0 at hi; exact_mod_cast hi
    by_cases npos : 0<nrm
    · right
      have id (w : Vec) : mult*evaluate f (p+B.mulVec w)=(gain:ℚ)*((orderNorm a b c).val (off+A.mulVec w):ℚ)+bias := by
        simpa [hz,mult] using identity w
      have level : (gain:ℚ)*(nrm:ℚ)+bias≤T := by rw [←id y]; exact mul_le_mul_of_nonneg_left hit scalePos.le
      have hng : nrm≤gain*nrm := by simpa using mul_le_mul_of_nonneg_right (show 1≤gain by omega) npos.le
      have hi : nrm≤(2:ℤ)^(U+1) := by
        have low := (abs_le.mp (pgrow _ sbi)).1
        have lin : (gain*nrm+bias:ℤ)≤(2:ℤ)^U := by exact_mod_cast level.trans (abs_le.mp tSize).2
        rw [pow_succ]; omega
      have next (j : ℤ) (s : |j|≤(2:ℤ)^U) := s.trans (pow_le_pow_right₀ (by decide : 1≤(2:ℤ)) (Nat.le_succ U))
      obtain ⟨k,kb,w,pass⟩ := raw_complete_on_slice P f t p B σ A off det d gain bias nrm (U+1)
        (next _ ra) (next _ rb) (next _ rc) (fun i j => next _ (rA i j)) (fun i => next _ (ro i))
        hi dp gp.le level id faces ⟨y,npos,le_refl _⟩
      exact ⟨nrm,k,npos,hi,kb,w,pass⟩
    · left; apply Apoint y inside hit; apply CubicNormDriftBounds.bits yn
      exact CubicNormDriftBounds.nonpositive_norm σ (2^U) (by exact_mod_cast ra) (by exact_mod_cast rb)
        (by exact_mod_cast rc) A off y (by exact_mod_cast rA) (by exact_mod_cast ro) columns yn (le_of_not_gt npos)
  · left; apply Apoint y inside hit; apply CubicNormDriftBounds.bits yn
    apply CubicNormDriftBounds.positive_drift σ (2^U) (by exact_mod_cast ra) (by exact_mod_cast rb)
      (by exact_mod_cast rc) A off h y (by exact_mod_cast rA) (by exact_mod_cast ro) (by exact_mod_cast rh) columns yn pos
      (gain:ℝ) (bias:ℝ) (T:ℝ) (by exact_mod_cast (show 1≤gain by omega))
      (by exact_mod_cast (abs_le.mp biasMax).1) (by exact_mod_cast (abs_le.mp tR).2)
    exact (sublevel y).mpr hit

end CubicSignedNormThreshold
