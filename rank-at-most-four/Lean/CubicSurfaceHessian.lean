import CubicSurfaceClassification

namespace CubicSurfaceHessian
open CubicPolyhedra CubicSingularJoins CubicSurfaceNodes CubicSurfaceField
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

private def axis (K : Type*) [Field K] (j : Fin 4) (i : Fin 3) : Vec 4 K :=
  fun k => if k=j.succAbove i then 1 else 0

/-- The Hessian in the three affine coordinates of the chart with coordinate j fixed. -/
def hessian (f : Objective 4) (j : Fin 4) (x : Vec 4 K) : Matrix (Fin 3) (Fin 3) K :=
  fun i k => mixed f (axis K j i) (axis K j k) x

private theorem diag (f : Objective 4) (x d : Vec 4 K) : mixed f x x d=2*polar f castQ x d := by
  unfold mixed polar; ring
private theorem sym (f : Objective 4) (x y d : Vec 4 K) : mixed f x y d=mixed f y x d := by
  unfold mixed; ring

theorem ordinary (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ) (one : d j=1)
    (pos : ∀ x,x ∉ Submodule.span ℝ {d} → 0 < polar f castQ x d) :
    (hessian f j d).det≠0 := by
  classical
  intro det
  obtain ⟨u,un,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  let e := axis ℝ j
  let x := ∑ i,u i • e i
  have xj : x j=0 := by simp [x,e,axis,Finset.sum_apply,Ne.symm (Fin.succAbove_ne _ _)]
  have lift (i) : x (j.succAbove i)=u i := by
    simp [x,e,axis,Finset.sum_apply,mul_ite]
  have out : x ∉ Submodule.span ℝ {d} := by
    intro hx; obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp hx
    have zero := congrFun h j
    simp only [Pi.smul_apply,smul_eq_mul,one,mul_one,xj] at zero
    rw [zero,zero_smul] at h
    exact un (funext (fun i => (lift i).symm.trans (congrFun h.symm _)))
  have val := congrArg (fun y : Fin 3 → ℝ => ∑ i,u i*y i) ker
  change (∑ i,u i*((hessian f j d).mulVec u i))=_ at val
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,hessian,Pi.zero_apply,mul_zero,add_zero] at val
  have id := quadratic_expansion f (e 0) (e 1) (e 2) d (u 0) (u 1) (u 2)
  have p := pos x out
  rw [show x=u 0 • e 0+u 1 • e 1+u 2 • e 2 by exact Fin.sum_univ_three _,id] at p
  change _= (0:ℝ) at val
  dsimp [e] at p
  simp only [diag,sym f (axis ℝ j 1) (axis ℝ j 0),sym f (axis ℝ j 2) (axis ℝ j 0),
    sym f (axis ℝ j 2) (axis ℝ j 1)] at val
  linarith only [show (0:ℝ)< 2*(u 0 ^ 2 * polar f castQ (axis ℝ j 0) d +
    u 1 ^ 2 * polar f castQ (axis ℝ j 1) d + u 2 ^ 2 * polar f castQ (axis ℝ j 2) d +
    u 0*u 1*mixed f (axis ℝ j 0) (axis ℝ j 1) d + u 0*u 2*mixed f (axis ℝ j 0) (axis ℝ j 2) d +
    u 1*u 2*mixed f (axis ℝ j 1) (axis ℝ j 2) d) from mul_pos (by norm_num) p,val]

theorem map_det (φ : K →+* L) (f : Objective 4) (j : Fin 4) (x : Vec 4 K) :
    φ (hessian f j x).det=(hessian f j (φ ∘ x)).det := by
  rw [φ.map_det]; congr 1
  ext i k
  change φ (mixed f _ _ x)=_
  rw [mixed_cast]
  have e (l) : φ ∘ axis K j l = axis L j l := by funext t; simp [axis,Function.comp_def,apply_ite]
  rw [e,e]; rfl

theorem conjugate_nodes (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ) (one : d j=1)
    (pos : ∀ x,x ∉ Submodule.span ℝ {d} → 0 < polar f castQ x d) (φ : coordField d →+* ℂ) :
    (hessian f j (φ ∘ coord d)).det≠0 := by
  have nz := ordinary f j d one pos
  have base : (hessian f j (coord d)).det ≠ 0 := by
    intro zero
    have h := map_det (algebraMap (coordField d) ℝ) f j (coord d)
    rw [zero,map_zero] at h; exact nz h.symm
  rw [←map_det]
  exact (map_ne_zero φ).mpr base

end CubicSurfaceHessian

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceHessian.ordinary,
    `CubicSurfaceHessian.map_det,
    `CubicSurfaceHessian.conjugate_nodes]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
