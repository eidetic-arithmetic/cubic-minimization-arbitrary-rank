import CubicNormAxisOrientation

namespace CubicTernaryPacketFields
open CubicPolyhedra CubicNormCertificates CubicCertificateLattice CubicOrientedPowerChart
open scoped Matrix

def multiplier (M A : Mat) (D : ℤ) := A.det^2*scale M D
def normGain (M A : Mat) (k : ℤ) := A.det^2*gain M k
def fieldRow (M A : Mat) (r : Vec) : Vec := M.det^6 • (A.det • Matrix.vecMul r A.adjugate)
def constant (M A : Mat) (off r : Vec) (h : ℤ) := M.det^6*(A.det^2*h-(A.det • Matrix.vecMul r A.adjugate) ⬝ᵥ off)
def width (T : ℕ) := 150*(T+1)
abbrev small (z : ℤ) (B : ℕ) := |z|≤(2:ℤ)^B

theorem times {x y : ℤ} {a b : ℕ} (h : small x a) (g : small y b) : small (x*y) (a+b) := by
  unfold small; rw [abs_mul,pow_add]; exact mul_le_mul h g (abs_nonneg _) (by positivity)
theorem power {x : ℤ} {a : ℕ} (h : small x a) (k : ℕ) : small (x^k) (a*k) := by
  unfold small; rw [abs_pow,pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) h _
theorem mono {x : ℤ} {a b : ℕ} (h : small x a) (le : a≤b) : small x b :=
  h.trans (pow_le_pow_right₀ (by decide) le)
theorem sub {x y : ℤ} {a : ℕ} (h : small x a) (g : small y a) : small (x-y) (a+1) := by
  unfold small; rw [pow_succ]; exact (abs_sub ..).trans ((add_le_add h g).trans_eq (by ring))

theorem determinant (M : Mat) (T : ℕ) (m : ∀ i j,small (M i j) T) : small M.det (3*T+3) := by
  apply (CubicTranslationHeight.det_bound M (by positivity) m).trans
  rw [pow_add (2:ℤ) (3*T) 3,Nat.mul_comm 3 T,pow_mul]; norm_num; linarith only [show (0:ℤ)≤((2:ℤ)^T)^3 by positivity]

theorem fields (M : Mat) (D k h : ℤ) (s r : Vec) (T : ℕ)
    (m : ∀ i j,small (M i j) T) (ds : small D T) (ks : small k T)
    (ss : ∀ i,small (s i) T) (hs : small h T) (rs : ∀ i,small (r i) T) :
    let A := linear M D k
    let off := offset M s k
    (∀ i j,small (A i j) (width T)) ∧ (∀ i,small (off i) (width T)) ∧
    small (multiplier M A D) (width T) ∧ small (normGain M A k) (width T) ∧
    (∀ i,small (fieldRow M A r i) (width T)) ∧ small (constant M A off r h) (width T) := by
  intro A off
  have adj := CubicSliceRowBits.adjugate_bits M T m
  have de := determinant M T m
  have o : small (direction M k) 0 := by simp [small,direction,(orient_spec _).1]
  have a (i j) : small (A i j) (3*T+1) := by
    change small ((direction M k*D)*M.adjugate i j) _
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,show 3*T=T+2*T by omega] using times (times o ds) (adj i j)
  have b (i) : small (off i) (3*T+3) := by
    have e := CubicAffineDifferenceHeight.pair_bound (by decide : 3≤4) (M.adjugate i) s (2*T+1) T (adj i) ss
    change small (direction M k*_) _
    apply mono (times o e); omega
  have da := determinant A _ a
  have aa := CubicSliceRowBits.adjugate_bits A (3*T+1) a
  have row (j) : small ((Matrix.vecMul r A.adjugate) j) (T+(2*(3*T+1)+1)+2) :=
    CubicAffineDifferenceHeight.pair_bound (by decide : 3≤4) r (fun i => A.adjugate i j) _ _ rs (fun i => aa i j)
  let B := (3*(3*T+1)+3)+(T+(2*(3*T+1)+1)+2)
  have rr (i) : small ((A.det • Matrix.vecMul r A.adjugate) i) B := times da (row i)
  have z := CubicAffineDifferenceHeight.pair_bound (by decide : 3≤4) (A.det • Matrix.vecMul r A.adjugate) off B (3*T+3) rr b
  have f := times (power da 2) hs
  have c := sub (mono f (b:=40*(T+1)) (by omega)) (mono z (b:=40*(T+1)) (by dsimp [B]; omega))
  have n : small (gain M k) ((3*T+3)*3+T) := by
    change abs (abs (M.det^3*k))≤_; rw [abs_abs]; exact times (power de 3) ks
  unfold width
  exact ⟨fun i j => mono (a i j) (by omega),fun i => mono (b i) (by omega),
    mono (times (power da 2) (times (power de 6) (power ds 3))) (by omega),
    mono (times (power da 2) n) (by omega),fun i => mono (times (power de 6) (rr i)) (by dsimp [B]; omega),
    mono (times (power de 6) c) (by omega)⟩
end CubicTernaryPacketFields
