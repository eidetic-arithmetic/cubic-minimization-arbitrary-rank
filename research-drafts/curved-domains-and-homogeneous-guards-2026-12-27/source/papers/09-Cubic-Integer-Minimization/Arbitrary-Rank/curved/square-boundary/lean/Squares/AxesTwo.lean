import Squares.Least

/-!
Two orthogonal directions, adjusted to have zero linear price. Neither
direction has to extend to a basis of the integer lattice.
-/
noncomputable section
namespace Squares.One.Guard
variable {I : Type} {Q : Guard I}

theorem independent [Fintype I] (hr : ¬ Module.finrank ℚ Q.A.range ≤ 1) :
    ∃ u v, 0 < Q.A u u ∧ 0 < Q.A v v ∧ Q.A u v = 0 := by
  have pos : ∃ u, 0 < Q.A u u := by
    by_contra! h
    apply hr
    apply finrank_le_one_iff.mpr
    refine ⟨0,?_⟩
    rintro ⟨y,x,rfl⟩
    refine ⟨0,Subtype.ext ?_⟩
    rw [zero_smul]
    exact (Q.sym.null Q.psd (le_antisymm (h x) (Q.psd x))).symm
  obtain ⟨u,hu⟩ := pos
  by_contra! h
  apply hr
  apply finrank_le_one_iff.mpr
  refine ⟨⟨Q.A u,u,rfl⟩,?_⟩
  rintro ⟨y,x,rfl⟩
  let r := Q.A u x / Q.A u u
  let v := x - r • u
  have hv : Q.A u v = 0 := by
    rw [show v = x-r • u from rfl,map_sub,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ hu.ne',sub_self]
  have eq : Q.A v = 0 := Q.sym.null Q.psd (le_antisymm
    (le_of_not_gt fun hp => h u v hu hp hv) (Q.psd v))
  rw [show v = x-r • u from rfl,map_sub,map_smul,sub_eq_zero] at eq
  exact ⟨r,Subtype.ext eq.symm⟩

def height (Q : Guard I) (o : I → ℤ) : Price (I → ℚ) :=
  -(Q.b+(2 : ℚ) • Q.A (castGrid o))

theorem difference (o : I → ℤ) (x : I → ℚ) :
    Q.val (castGrid o+x) = Q.val (castGrid o) + Q.A x x - Q.height o x := by
  simp only [height,val,map_add,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    smul_eq_mul,Q.sym x (castGrid o)]
  ring

structure Axes (Q : Guard I) (o : I → ℤ) where
  u : I → ℚ
  v : I → ℚ
  k : I → ℚ
  up : 0 < Q.A u u
  vp : 0 < Q.A v v
  orth : Q.A u v = 0
  null : Q.A k = 0
  hu : Q.height o u = 0
  hv : Q.height o v = 0
  hk : Q.height o k = 1

variable {o : I → ℤ}

theorem two_axes [Fintype I] (hr : ¬ Module.finrank ℚ Q.A.range ≤ 1)
    (hb : ¬ Q.Static) (o : I → ℤ) : Nonempty (Axes Q o) := by
  obtain ⟨u,v,hu,hv,he⟩ := independent hr
  unfold Static at hb
  push Not at hb
  obtain ⟨w,hw,hn⟩ := hb
  let H := Q.height o
  have ne : H w ≠ 0 := by
    simp only [H,height,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Q.sym (castGrid o) w,hw,LinearMap.zero_apply,smul_zero,add_zero,neg_ne_zero]
    exact hn
  let k := (H w)⁻¹ • w
  have hk : H k = 1 := by rw [show k = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ ne]
  have null : Q.A k = 0 := by simp only [k,map_smul,hw,smul_zero]
  let adj := fun x => x - (H x) • k
  have kill (x) : H (adj x) = 0 := by simp [adj,hk]
  have same (x y) : Q.A (adj x) (adj y) = Q.A x y := by
    simp only [adj,map_sub,map_smul,null,smul_zero,sub_zero,Q.sym x k,LinearMap.zero_apply]
  exact ⟨adj u,adj v,k,(same u u).symm ▸ hu,(same v v).symm ▸ hv,
    (same u v).trans he,null,kill u,kill v,hk⟩

end Squares.One.Guard
