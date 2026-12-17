import CubicBinaryNormSlice
import CubicSignedNormThreshold

namespace CubicSignedBinaryThreshold
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicOrderBalance
open CubicNormPolyhedron CubicPolyhedra RationalProjection OneRecessionDirection
open CubicPrincipalStates CubicSignedNormThreshold CubicBinaryNormSlice CubicRawWitnessBudget CubicNormChainPacket
open scoped Matrix

def BinaryPass {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ) (w : ℕ) :=
  ∃ (b : Positions n (P.map (CubicRawBitInput.row w)).length → Block w)
     (c : Packet (CubicBalancedGenerators.steps w) (CubicNormChainBudget.B w)),
    (raw P f t w b c).1=true ∧ (raw P f t w b c).2≤gateBound n P.length f.length w

def chart {n} (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (a b c k : ℤ)
    (A : Mat) (off : Vec) (d gain bias T : ℤ) : Chart n ℤ :=
  ⟨p,B,off,fun i => match i with
    | .a => a | .b => b | .c => c | .k => k | .m i j => A i j | .d => d | .gain => gain
    | .bias => bias | .ceiling => T | .denominator | .numT | .denT => 0⟩

theorem lift_word {n} (P : List (Inequality n)) (f : Objective n) (t : ℚ) (p : Point n)
    (B : Matrix (Fin n) (Fin 3) ℤ) (a b c k : ℤ) (A : Mat) (off : Vec) (d gain bias T : ℤ)
    (S v : ℕ) (old : Word v) (ok : rawTest P f t p B a b c k A off d gain bias T v old=true)
    (sz : (chart p B a b c k A off d gain bias T).small S) :
    BinaryPass P f t (pureWidth n (inputBits P f t) S) := by
  simp only [rawTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨field,det⟩,amb⟩ := ok
  simp only [ambientTest,Bool.and_eq_true,decide_eq_true_eq] at amb
  obtain ⟨⟨⟨dp,gainNN,level⟩,id⟩,w⟩ := amb
  simp only [wordTest,Bool.and_eq_true] at w
  obtain ⟨aθ,u,v',sig⟩ := field_sound a b c k field
  exact CubicBinaryNormSlice.complete P f t (chart p B a b c k A off d gain bias T) S sz sig field det dp gainNN level id
    ((test_faces sig _).mp w.1) (CubicCertificateLattice.verify_sound w.2)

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
    let L := inputBits P f t
    let U := chartWidth n L S
    PointPass P f t U ∨ BinaryPass P f t (pureWidth n L (U+4)) := by
  let L := inputBits P f t
  let U := chartWidth n L S
  obtain done|⟨T,k,tp,cap,kcap,word,pass⟩ := CubicSignedNormThreshold.complete P f t rank4 p B σ A off h det d gain bias dp gp
    S ha hb hc sa soff sh sp sb sd sg sbi columns faces identity yes
  · exact Or.inl done
  right
  change T≤(2:ℤ)^(U+1) at cap
  change |k|≤4*(2:ℤ)^(U+1)+1 at kcap
  have su : S≤U+4 := by dsimp [U,chartWidth]; omega
  have inc (x : ℤ) (v : |x|≤(2:ℤ)^S) := v.trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) su)
  have tk : |k|≤(2:ℤ)^(U+4) := by
    rw [show U+4=(U+1)+3 by omega,pow_add]; norm_num
    linarith only [kcap,show 1≤(2:ℤ)^(U+1) from one_le_pow₀ (by decide)]
  have tt : |T|≤(2:ℤ)^(U+4) := by
    rw [abs_of_pos tp]; exact cap.trans (pow_le_pow_right₀ (by decide) (by omega))
  apply lift_word P f t p B a b c k A off d gain bias T (U+4) (U+1) word pass
  refine ⟨fun i => inc _ (sp i),fun i j => inc _ (sb i j),fun i => inc _ (soff i),?_⟩
  intro i
  cases i with
  | a => exact inc _ ha
  | b => exact inc _ hb
  | c => exact inc _ hc
  | k => exact tk
  | d => exact inc _ sd
  | gain => exact inc _ sg
  | bias => exact inc _ sbi
  | ceiling => exact tt
  | m i j => exact inc _ (sa i j)
  | denominator | numT | denT => exact abs_zero.le.trans (by positivity)

end CubicSignedBinaryThreshold
