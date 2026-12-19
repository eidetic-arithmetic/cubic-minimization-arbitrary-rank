import CubicRays

/-! Algebraic conic generation on the chart of a preferred point.
Lineality in the surrounding polyhedron is allowed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
variable {ι κ : Type} {p : Model ι κ} {d x v w y z : Space ι}
variable [Fintype ι] [Fintype κ]

theorem EndFlag.pointed (hf : p.EndFlag y d z)
    (hg : p.GridLower) (hi : p.IntegralWalls) (hy : Free y) (hr : p.Regular)
    (hv : v ∈ p.U d) (h0 : ∀ j, p.wall j v = 0) : v = 0 := by
  have hh := ((hg.signs hi).flat_iff hf.inside hf.dir).mpr hv
  have h1 := hg.psd hi hy hf hh (show p.K v from fun j => (h0 j).ge)
  have h2 := hg.psd hi hy hf hh.neg (show p.K (-v) from fun j => by simp [h0])
  have he (x) : p.B v x x = 0 := by
    have hp := h1 x
    have hn := h2 x
    simp only [H,map_neg,LinearMap.neg_apply] at hp hn
    linarith
  apply hr
  intro u w
  have h := he (u+w)
  simp only [map_add,LinearMap.add_apply,he,p.swap' v w u] at h
  linarith

theorem EndFlag.conic (hf : p.EndFlag y d z)
    (hg : p.GridLower) (hi : p.IntegralWalls) (hp : p.RationalData)
    (hy : Free y) (hr : p.Regular) (hx : p.Dir x) :
    Conic (fun v => p.Dir v ∧ AlgV v) x := by
  have hs := hg.signs hi
  let C : RayCone ι κ := {
    W := p.U d
    L := LinearMap.pi p.wall
    pointed := fun _ hv h0 => hf.pointed hg hi hy hr hv (fun j => congrFun h0 j)
    stable := fun δ _ => hp.diff_U δ hs hf.inside hf.dir
    comm := fun δ x => funext fun j => (δ.form (hi j).rat x).symm }
  have he : C.In = p.Dir := by
    funext v
    rw [hs.dir_iff hf.inside hf.dir,and_comm]
    rfl
  have hh : C.In x := he.symm ▸ hx
  simpa only [he] using hh.decompose

omit [Fintype ι] in
theorem EndFlag.orth (hf : p.EndFlag y d z) (hs : p.Signs)
    (hv : p.Dir v) (hw : p.Dir w) : p.Orth v w := by
  have hu := ((hs.dir_iff hf.inside hf.dir).mp hv).2
  have hw' := p.U_le _ ((hs.dir_iff hf.inside hf.dir).mp hw).2
  exact ⟨hs.W_cross hf.inside hf.dir (p.U_le _ hu) hw', (mem_U.mp hu).2 w hw'⟩

#print axioms EndFlag.conic
end CubicMin.Model
