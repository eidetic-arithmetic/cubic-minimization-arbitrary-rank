import Squares.Cosets

/-!
A rational price on an integer lattice has discrete image. On any submodule
with nonzero image it admits one negative step generating the whole image.
-/
noncomputable section
namespace Squares.One.Lattice
open Set
variable {I : Type} [Fintype I]

abbrev Charge (I : Type) := (I → ℤ) →ₗ[ℤ] ℚ

theorem denominator (L : Charge I) :
    ∃ d : ℚ, 0 < d ∧ ∀ v, ∃ a : ℤ, d*L v = a := by
  classical
  let e := fun i : I => (Pi.single i 1 : I → ℤ)
  obtain ⟨D,hD,z,hz⟩ := common_denominator (fun i => L (e i))
  refine ⟨D,by positivity,fun v => ⟨∑ i, v i * z i,?_⟩⟩
  have sum : ∑ i, v i • e i = v := by
    simp only [e,← Pi.single_smul]
    simpa using Finset.univ_sum_single v
  conv_lhs => rw [← sum]
  rw [map_sum,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (z i : ℚ) = D*L (e i) := congrFun hz i
  rw [map_smul,Int.cast_mul,he,zsmul_eq_mul]
  ring

theorem discrete (L : Charge I) {D : Set (I → ℤ)} {B : ℚ}
    (bound : ∀ z ∈ D, |L z| ≤ B) : (L '' D).Finite := by
  obtain ⟨d,hd,h⟩ := denominator L
  let M := ⌈d*B⌉
  apply ((finite_Icc (-M) M).image (fun a : ℤ => (a : ℚ)/d)).subset
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha⟩ := h z
  have hle : |(a : ℚ)| ≤ M := by
    rw [← ha,abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (bound z hz) hd.le).trans (Int.le_ceil _)
  have h' : |a| ≤ M := by exact_mod_cast hle
  exact ⟨a,abs_le.mp h',(div_eq_iff hd.ne').mpr (by rw [← ha,mul_comm])⟩

theorem generator (L : Charge I) (S : Submodule ℤ (I → ℤ))
    (nz : ∃ z ∈ S, L z ≠ 0) :
    ∃ u ∈ S, L u < 0 ∧ ∀ z ∈ S, ∃ k : ℤ, L z = (k : ℚ)*L u := by
  obtain ⟨d,hd,h⟩ := denominator L
  let P := fun m : ℤ => 0 < m ∧ ∃ u ∈ S, d*L u = m
  have nonempty : ∃ m, P m := by
    obtain ⟨w,hw,hne⟩ := nz
    have pos : ∃ v ∈ S, 0 < L v := by
      rcases lt_or_gt_of_ne hne with hl | hr
      · exact ⟨-w,S.neg_mem hw,by simpa using neg_pos.mpr hl⟩
      exact ⟨w,hw,hr⟩
    obtain ⟨v,hv,hp⟩ := pos
    obtain ⟨m,hm⟩ := h v
    exact ⟨m,Int.cast_pos.mp (hm ▸ mul_pos hd hp),v,hv,hm⟩
  obtain ⟨m,⟨hm,u,hu,he⟩,least⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0,fun _ hx => hx.1.le⟩ nonempty
  have hp : 0 < L u := pos_of_mul_pos_right (he.symm ▸ Int.cast_pos.mpr hm) hd.le
  refine ⟨-u,S.neg_mem hu,by rw [map_neg]; exact neg_neg_of_pos hp,?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := h z
  have eq : d*L (z - (a/m) • u) = ((a%m : ℤ) : ℚ) := by
    rw [map_sub,map_smul,zsmul_eq_mul,mul_sub,ha,mul_left_comm,he]
    exact_mod_cast (show a - a/m*m = a%m by linarith only [Int.ediv_mul_add_emod a m])
  have hr := Int.emod_nonneg a hm.ne'
  have zero : a%m = 0 := by
    by_contra! bad
    exact (Int.emod_lt_of_pos a hm).not_ge
      (least _ ⟨lt_of_le_of_ne hr (Ne.symm bad),_,S.sub_mem hz (S.smul_mem (a/m) hu),eq⟩)
  refine ⟨-(a/m),?_⟩
  rw [zero,Int.cast_zero,map_sub,map_smul,zsmul_eq_mul] at eq
  rw [map_neg,Int.cast_neg,neg_mul_neg]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hd.ne')

end Squares.One.Lattice
