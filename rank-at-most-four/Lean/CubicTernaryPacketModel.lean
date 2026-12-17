import CubicTernaryPacketFields

namespace CubicTernaryPacketModel
open CubicPolyhedra CubicNormCertificates CubicCertificateLattice CubicOrderBalance CubicDenseCertificates
open CubicIntegerJets CubicTernaryAffineNorm CubicOrientedPowerChart CubicTernaryPacketFields
open CubicStrictCellFaces CubicNormPolyhedron CubicPrincipalStates
open scoped Matrix

structure Model (g : Input 3) (S : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  θ : ℝ
  u : ℝ
  v : ℝ
  sig : Signature a b c θ u v
  A : Mat
  off : Vec
  r : Vec
  d : ℤ
  k : ℤ
  h : ℤ
  full : A.det≠0
  dp : 0<d
  kp : 0<k
  bounds : small a S ∧ small b S ∧ small c S ∧ (∀ i j,small (A i j) S) ∧
    (∀ i,small (off i) S) ∧ (∀ i,small (r i) S) ∧ small d S ∧ small k S ∧ small h S
  cols : ∀ j,0<realValue θ (A.transpose j)
  interior : ∀ i,0<axisParameter A u v i
  identity : ∀ x : Vec,d*evalZ g x=k*(orderNorm a b c).val (off+A.mulVec x)+r ⬝ᵥ (off+A.mulVec x)+h

theorem assemble (g : Input 3) (M : Mat) (D k h a b c : ℤ) (s r : Vec) (θ u v : ℝ) (sig : Signature a b c θ u v)
    (det : M.det≠0) (dp : 0<D) (kn : k≠0) (cop : ∀ j,0≤leadZ g (TernarySlices.axisZ j))
    (factor : ∀ x : Vec,M.det^3*leadZ g x=k*(orderNorm a b c).val (M.adjugate.mulVec x))
    (drift : ∀ x : Vec,D^3*evalZ g x=leadZ g (arg D s x)+(h+CubicShortKernel.pair r x))
    (d : Fin 3 → ℝ) (pos : ∀ i,0<d i) (w : ℝ) (ray : axisParameter (linear M D k) u v=w • d)
    (T : ℕ) (ma : ∀ i j,small (M i j) T) (ds : small D T) (ks : small k T) (ss : ∀ i,small (s i) T)
    (hs : small h T) (rs : ∀ i,small (r i) T) (asize : small a T) (bs : small b T) (cs : small c T) :
    Nonempty (Model g (CubicTernaryPacketFields.width T)) := by
  let A := linear M D k
  let off := offset M s k
  obtain ⟨full,sd,sg⟩ := valid M det D k dp kn
  obtain ⟨aa,oo,mm,gg,rr,cc⟩ := fields M D k h s r T ma ds ks ss hs rs
  have cols := CubicNormAxisOrientation.columns g M D k a b c sig det kn dp cop factor
  have strict := CubicNormAxisOrientation.positive A full θ u v w sig.pos d pos ray cols
  have lift {x : ℤ} (xs : small x T) := mono xs (show T≤CubicTernaryPacketFields.width T by unfold CubicTernaryPacketFields.width; omega)
  refine ⟨⟨a,b,c,θ,u,v,sig,A,off,fieldRow M A r,multiplier M A D,normGain M A k,constant M A off r h,
    full,mul_pos (sq_pos_of_ne_zero full) sd,mul_pos (sq_pos_of_ne_zero full) sg,
    ⟨lift asize,lift bs,lift cs,aa,oo,rr,mm,gg,cc⟩,cols,strict,?_⟩⟩
  intro x
  have eq := CubicOrientedPowerChart.identity g M D k a b c h s r factor drift x
  have aff := clear_row A off r h x
  change scale M D*evalZ g x=gain M k*(orderNorm a b c).val (off+A.mulVec x)+M.det^6*(h+r ⬝ᵥ x) at eq
  unfold multiplier normGain constant fieldRow
  rw [smul_dotProduct]; change _=_+M.det^6*(_ ⬝ᵥ _)+_
  linear_combination A.det^2*eq + M.det^6*aff
end CubicTernaryPacketModel
