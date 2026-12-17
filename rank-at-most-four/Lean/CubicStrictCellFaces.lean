import CubicSignedBinaryThreshold
namespace CubicStrictCellFaces
open CubicPolyhedra CubicNormCertificates CubicCertificateLattice CubicNormPolyhedron RationalProjection
open scoped Matrix

noncomputable def axisParameter (A : Mat) (u v : ℝ) : Fin 3 → ℝ :=
  ((backward A).map (Rat.castHom ℝ)).mulVec (axis u v)

theorem along_preRow (A : Mat) (q : Fin 3 → ℚ) (r : Inequality 3) (u v : ℝ) :
    along (preRow (backward A) q r).coeff u v=
      ∑ i,(r.coeff i:ℝ)*axisParameter A u v i := by
  change (∑ j,((∑ i,r.coeff i*backward A i j:ℚ):ℝ)*axis u v j)=_
  simp only [Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,axisParameter,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; simp [mul_assoc]

theorem transformed (A : Mat) (off : Vec) (u v : ℝ) (p : Inequality 3)
    (strict : ∀ i,0<axisParameter A u v i) (nonpos : ∀ i,p.coeff i≤0) (rhs : 0≤p.rhs) :
    let r := preRow (backward A) (-((backward A).mulVec (rational off))) p
    along r.coeff u v<0 ∨ (r.coeff=0 ∧ 0≤r.rhs) := by
  by_cases h : p.coeff=0
  · right; simp [preRow,h,dot,rhs]
  · left; rw [along_preRow]
    obtain ⟨i,ne⟩ : ∃ i,p.coeff i≠0 := by simpa [funext_iff] using h
    apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast nonpos i) (strict i).le)
    exact ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (nonpos i) ne) (strict i)⟩

theorem faces {n : ℕ} (A : Mat) (off : Vec) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (P : List (Inequality n)) (u v : ℝ) (strict : ∀ i,0<axisParameter A u v i)
    (anchor : inPoly P (rational p)) (rays : ∀ j,inRec P (rational (B.transpose j))) :
    Faces (sliceRows A off p B P) u v := by
  intro h hh
  obtain ⟨_,h1,rfl⟩ := List.mem_map.mp hh
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h1
  apply transformed _ _ _ _ _ strict
  · intro j; exact rays j r hr
  · exact sub_nonneg.mpr (anchor r hr)
end CubicStrictCellFaces
