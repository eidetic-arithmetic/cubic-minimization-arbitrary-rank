import CubicDerivedTernaryChart
import CubicSignedBinaryThreshold

namespace CubicTernaryBinaryBridge
open CubicPolyhedra RationalProjection OneRecessionDirection CubicRawWitnessBudget CubicSignedNormThreshold
open CubicIntegerJets CubicTernaryPacketModel CubicCertificateLattice CubicNormCertificates CubicTernaryPacketFields
open CubicBinaryNormSlice CubicSignedBinaryThreshold CubicStrictCellFaces
open scoped Matrix
variable {n : ℕ}

def budget (L S W : ℕ) := S+W+3*L+3

theorem from_model (P : List (Inequality n)) (f : Objective n) (t : ℚ) (rank4 : rank P≤4)
    (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (g : Input 3) (W S : ℕ) (M : Model g S)
    (ps : ∀ i,small (p i) W) (bs : ∀ i j,small (B i j) W)
    (anchor : inPoly P (rational p)) (rays : ∀ j,inRec P (rational (B.transpose j)))
    (pull : ∀ y : Vec,(evalZ g y:ℚ)=(t.den:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec y)-
      (CubicClearInput.denom f:ℚ)*t.num)
    (yes : ∃ y : Vec,(∀ i,0≤y i) ∧ inPoly P (rational (p+B.mulVec y)) ∧ evaluate f (p+B.mulVec y)≤t) :
    let L := inputBits P f t
    let U := chartWidth n L (budget L S W)
    PointPass P f t U ∨ BinaryPass P f t (pureWidth n L (U+4)) := by
  let L := inputBits P f t
  let V := budget L S W
  let d := M.d*(t.den:ℤ)
  let h := M.h+M.d*(CubicClearInput.denom f:ℤ)*t.num
  obtain ⟨qa,qb,qc,qA,qo,qr,qd,qk,qh⟩ := M.bounds
  have sw : S≤V := by dsimp [V,budget]; omega
  have ww : W≤V := by dsimp [V,budget]; omega
  have tf := (CubicRawWitnessBudget.fields P f t L le_rfl).2.2
  have num : small t.num L := by change |t.num|≤_; rw [←Int.natCast_natAbs]; exact_mod_cast tf.1.le
  have den : small (t.den:ℤ) L := by rw [small,abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast tf.2.le
  have fd : small (CubicClearInput.denom f:ℤ) L := by
    have u := (CubicRawRayWitness.shifted_size P f t).1
    change _+CubicClearInput.fields f≤L at u
    rw [small,abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (CubicClearInput.denominator_bound f).trans (Nat.pow_le_pow_right (by decide) (by omega : CubicClearInput.fields f≤L))
  have hs : small h V := by
    have pr := times (times qd fd) num
    have sh := CubicTernaryPacketFields.mono qh (show S≤S+L+L by omega)
    have z := (abs_add_le M.h (M.d*↑(CubicClearInput.denom f)*t.num)).trans (add_le_add sh pr)
    have e : (2:ℤ)^(S+L+L)+2^(S+L+L)=2^((S+L+L)+1) := by rw [pow_succ]; ring
    exact CubicTernaryPacketFields.mono (z.trans_eq e) (by dsimp [V,budget]; omega)
  apply CubicSignedBinaryThreshold.complete P f t rank4 p B M.sig M.A M.off M.r M.full d M.k h
    (mul_pos M.dp (by exact_mod_cast t.den_pos)) M.kp V
    (mono qa sw) (mono qb sw) (mono qc sw) (fun i j => mono (qA i j) sw) (fun i => mono (qo i) sw)
    (fun i => mono (qr i) sw) (fun i => mono (ps i) ww) (fun i j => mono (bs i j) ww)
    (mono (times qd den) (by dsimp [V,budget]; omega)) (mono qk sw) hs M.cols
    (faces M.A M.off p B P M.u M.v M.interior anchor rays) _ yes
  intro y
  have z := M.identity y
  have eq := congrArg (fun t : ℤ => (t:ℚ)) z
  push_cast at eq; rw [pull] at eq
  dsimp only [d,h]; push_cast; linear_combination eq

end CubicTernaryBinaryBridge
