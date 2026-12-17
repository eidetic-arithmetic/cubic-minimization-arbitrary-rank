import CubicNormCertificates
import CubicThresholdGeometry
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace CubicCertificateLattice
open CubicNormCertificates

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

/-- Multiples of the signed determinant already belong to the column lattice. -/
theorem coset_of_residue (A : Mat) (c z r h : Vec)
    (hr : r = c + A.mulVec h) (hz : ∀ i, Int.ModEq A.det (r i) (z i)) :
    ∃ y, z = c + A.mulVec y := by
  have H (i) : ∃ k : ℤ, z i - r i = A.det * k := Int.modEq_iff_dvd.mp (hz i)
  choose k hk using H
  have eqn : z = r + A.det • k := by
    ext i
    change z i = r i + A.det * k i
    linarith only [hk i]
  refine ⟨h + A.adjugate.mulVec k,?_⟩
  rw [eqn,hr,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec_assoc,Matrix.one_mulVec,add_assoc]

structure Certificate where
  steps : List Step
  lastMap : Map3
  value : ℤ
  residueLift : Vec

def seed : Vec := ![1,0,0]

/-- Only the coefficients of the forms and small residues enter this computation. -/
def verify (norm : Expr) (A : Mat) (c : Vec) (T : ℤ) (cert : Certificate) : Bool :=
  match walk A.det norm (reduce A.det seed) cert.steps with
  | none => false
  | some (g,v) => decide (norm.val seed = 1 ∧ 0 < cert.value ∧ cert.value ≤ T ∧
      (norm.sub cert.lastMap).equal (.mul (.c cert.value) g) = true ∧
      applyMap cert.lastMap v = c + A.mulVec cert.residueLift)

theorem verify_sound {norm : Expr} {A : Mat} {c : Vec} {T : ℤ} {cert : Certificate}
    (pass : verify norm A c T cert = true) :
    ∃ y, 0 < norm.val (c + A.mulVec y) ∧ norm.val (c + A.mulVec y) ≤ T := by
  unfold verify at pass
  split at pass
  next => contradiction
  next ans e =>
    obtain ⟨h₀,hpos,hT,hform,hcos⟩ := of_decide_eq_true pass
    have start (i) : Int.ModEq A.det (seed i) (reduce A.det seed i) := by
      simp [Int.ModEq,reduce]
    obtain ⟨z,hn,hz⟩ := endpoint _ h₀ start e hform
    obtain ⟨y,hy⟩ := coset_of_residue A c z _ _ hcos (fun i => (hz i).symm)
    rw [hy] at hn
    exact ⟨y,hn.symm ▸ hpos,hn.symm ▸ hT⟩

/-- Link acceptance of an explicit certificate to an actual orthant point. -/
theorem verify_orthant {norm : Expr} {A : Mat} {c : Vec} {T : ℤ} {cert : Certificate}
    (orbit : CubicThresholdGeometry.NormOrbit)
    (chart : ∀ y, orbit.norm y = norm.val (c + A.mulVec y))
    (pass : verify norm A c T cert = true) :
    ∃ y, CubicThresholdGeometry.nonnegative y ∧ 0 < orbit.norm y ∧ orbit.norm y ≤ T := by
  obtain ⟨x,h,l⟩ := verify_sound pass
  rw [←chart] at h l
  obtain ⟨y,hy,hN⟩ := CubicThresholdGeometry.lift_positive orbit x h
  exact ⟨y,hy,hN.symm ▸ h,hN.symm ▸ l⟩

end CubicCertificateLattice
