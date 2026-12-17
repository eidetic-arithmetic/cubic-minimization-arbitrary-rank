import CubicPowerNormTransport
namespace CubicOrientedPowerChart
open CubicPolyhedra CubicIntegerJets CubicPowerNormTransport CubicTernaryAffineNorm TernarySlices
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicPrincipalStates CubicOrderBalance
open scoped Matrix

def orient (k : ℤ) := if 0≤k then (1:ℤ) else -1
theorem orient_spec (k : ℤ) : |orient k|=1 ∧ orient k^3*|k|=k ∧ orient k≠0 := by
  by_cases h : 0≤k
  · simp [orient,h,abs_of_nonneg h]
  · simp [orient,h,abs_of_neg (lt_of_not_ge h)]

theorem norm_scale (a b c v : ℤ) (z : Vec) :
    (orderNorm a b c).val (v • z)=v^3*(orderNorm a b c).val z := by
  rw [orderNorm_val,orderNorm_val]
  have eq : columns (·+·) (·*·) a b c (v • z)=v • columns (·+·) (·*·) a b c z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [columns] <;> ring
  rw [eq,Matrix.det_smul,Fintype.card_fin]

def direction (M : Mat) (k : ℤ) := orient (M.det^3*k)
def linear (M : Mat) (D k : ℤ) : Mat := (direction M k*D) • M.adjugate
def offset (M : Mat) (s : Vec) (k : ℤ) : Vec := direction M k • (M.adjugate.mulVec s)
def gain (M : Mat) (k : ℤ) := |M.det^3*k|
def scale (M : Mat) (D : ℤ) := M.det^6*D^3

theorem image (M : Mat) (D k : ℤ) (s x : Vec) :
    offset M s k+(linear M D k).mulVec x=direction M k • M.adjugate.mulVec (arg D s x) := by
  have e : arg D s x=D • x+s := by rfl
  rw [linear,Matrix.smul_mulVec_assoc,e,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_smul,add_comm]; rfl

theorem valid (M : Mat) (det : M.det≠0) (D k : ℤ) (dp : 0<D) (kn : k≠0) :
    (linear M D k).det≠0 ∧ 0<scale M D ∧ 0<gain M k := by
  have o := (orient_spec (M.det^3*k)).2.2
  have e : 0<M.det^6 := by rw [show (6:ℕ)=2*3 by decide,pow_mul]; exact pow_pos (sq_pos_of_ne_zero det) _
  refine ⟨?_,mul_pos e (pow_pos dp _),abs_pos.mpr (mul_ne_zero (pow_ne_zero _ det) kn)⟩
  rw [linear,Matrix.det_smul,Matrix.det_adjugate]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero o dp.ne')) (pow_ne_zero _ det)

theorem leading (g : Input 3) (M : Mat) (k a b c : ℤ)
    (factor : ∀ x : Vec,M.det^3*leadZ g x=k*(orderNorm a b c).val (M.adjugate.mulVec x)) (x : Vec) :
    M.det^6*leadZ g x=gain M k*(orderNorm a b c).val (direction M k • M.adjugate.mulVec x) := by
  rw [norm_scale,show gain M k*(direction M k^3*(orderNorm a b c).val (M.adjugate.mulVec x))=
      (direction M k^3*gain M k)*(orderNorm a b c).val (M.adjugate.mulVec x) by ring,
    show direction M k^3*gain M k=M.det^3*k from (orient_spec _).2.1]
  linear_combination M.det^3*factor x

theorem identity (g : Input 3) (M : Mat) (D k a b c h : ℤ) (s row : Vec)
    (factor : ∀ x : Vec,M.det^3*leadZ g x=k*(orderNorm a b c).val (M.adjugate.mulVec x))
    (drift : ∀ x : Vec,D^3*evalZ g x=leadZ g (arg D s x)+(h+CubicShortKernel.pair row x)) (x : Vec) :
    scale M D*evalZ g x=gain M k*(orderNorm a b c).val (offset M s k+(linear M D k).mulVec x)+
      M.det^6*(h+CubicShortKernel.pair row x) := by
  rw [image,←leading g M k a b c factor,scale,mul_assoc,drift]; ring

theorem clear_row (A : Mat) (off row : Vec) (h : ℤ) :
    let v := Matrix.vecMul row A.adjugate
    let r := A.det • v
    let b := A.det^2*h-r ⬝ᵥ off
    ∀ x : Vec,A.det^2*(h+row ⬝ᵥ x)=r ⬝ᵥ (off+A.mulVec x)+b := by
  intro v r b x
  have eq : v ⬝ᵥ (A.mulVec x)=A.det*(row ⬝ᵥ x) := by
    change (Matrix.vecMul row A.adjugate) ⬝ᵥ (A.mulVec x)=_
    rw [←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_smul]; rfl
  rw [dotProduct_add,show r ⬝ᵥ (A.mulVec x)=A.det*(v ⬝ᵥ (A.mulVec x)) from smul_dotProduct ..,eq]
  dsimp only [b]; ring
end CubicOrientedPowerChart
