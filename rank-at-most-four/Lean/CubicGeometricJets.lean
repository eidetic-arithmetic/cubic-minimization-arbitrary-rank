import CubicConcaveDirection

namespace CubicGeometricJets
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality
open CubicShiftedJets CubicCriticalTail CubicSecondOrder TernaryLeading CubicChartWitness
variable {n : ℕ}

theorem leading (f : Input n) (x : V n) : value (part 3 f) x=form (objective f) x := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨a,m⟩; cases m <;>
      simp [part,deg,objective,cons_value,CubicShiftedJets.mon,form,monH] at ih ⊢ <;> linarith only [ih]

theorem quadratic (f : Input (n+1)) (x : V (n+1)) : value (part 2 f) x=quad (objective f) x := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨a,m⟩; cases m <;>
      simp [part,deg,objective,cons_value,CubicShiftedJets.mon,quad,monQ] at ih ⊢ <;> linarith only [ih]

theorem gradient (f : Input (n+1)) (x : V (n+1)) : value (inward f) x=derivH (objective f) x 1 := by
  apply (coordinate_derivative f x).unique
  simpa only [leading,Pi.one_apply,mul_one] using derivative (objective f) x 1

theorem scale_gradient (f : Objective (n+1)) (x : V (n+1)) (r : ℝ) :
    derivH f (fun i => r*x i) 1=r^2*derivH f x 1 := by
  induction f with
  | nil => simp [derivH]
  | cons t f ih =>
    change (t.1:ℝ)*jetTerm _ _ t.2+derivH f _ _=_*((t.1:ℝ)*jetTerm _ _ t.2+derivH f _ _)
    rw [ih]; cases t.2 <;> simp [jetTerm] <;> ring

theorem scaled_critical (f : Input (n+1)) (u : V (n+1)) (s : Shell u)
    (h₃ : value (part 3 f) u=0) (h₁ : value (inward f) u=0) (h₂ : value (part 2 f) u≤0)
    (v : Point (n+1)) (r : ℝ) (hr : 0<r) (eq : castPoint v=fun i => r*u i) :
    critical (objective f) v := by
  have e (i) : ((v i):ℝ)=r*u i := congrFun eq i
  have nz : v≠0 := by
    obtain ⟨j,hj⟩ := s.2; intro h; have z := e j; rw [h,hj] at z; simp at z; linarith
  refine ⟨nz,fun i => ?_,?_,?_,?_⟩
  · have p : (0:ℝ)≤v i := (e i).symm ▸ mul_nonneg hr.le (s.1.1 i)
    exact_mod_cast p
  · have a := lead_eq (objective f) v
    change (_:ℝ)=form _ (castPoint v) at a
    rw [eq,form_scale,←leading,h₃,mul_zero] at a
    exact_mod_cast a
  · have a := delta_quad (objective f) v
    rw [eq,scale_gradient,←gradient,h₁,mul_zero] at a
    exact_mod_cast a
  · have a := lowQ_eq (objective f) v
    change (_:ℝ)=quad _ (castPoint v) at a
    have eq' : castPoint v=r • u := eq
    rw [eq',quad_scale,←quadratic] at a
    have p := a.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h₂)
    exact_mod_cast p

end CubicGeometricJets
