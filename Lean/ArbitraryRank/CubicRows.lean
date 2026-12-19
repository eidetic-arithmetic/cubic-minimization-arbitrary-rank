import CubicSection

/-! The energy conditions on short columns follow from ordinary
linear forms. No test asks the arithmetic theorem to control a quadratic
form, or to use varying coefficients. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {f : Marked ι} {u v w x y : Space ι}

variable [Fintype ι]

def Marked.rows (f : Marked ι) (u : Space ι) : Op ι :=
  LinearMap.pi fun j => f.B u (unitV j)

theorem Marked.rows_apply (f : Marked ι) (u x : Space ι) (j : ι) :
    f.rows u x j = f.B u (unitV j) x := rfl

theorem Marked.Real.rows (h : f.Real) (hu : StdV u) : StdMap (f.rows u) :=
  fun _ hx j => h.2 hu (unitV_std j) hx

theorem Marked.Rational.rows (h : f.Rational) (hu : AlgV u) : AlgMap (f.rows u) :=
  fun _ hx j => h.alg hu (unitV_alg j) hx

theorem Marked.rows_eval (f : Marked ι) (u x y : Space ι) :
    f.B u x y = ∑ j, y j * f.rows u x j := by
  simpa only [rows_apply, f.swap' u (unitV _) x] using Form.expand (f.B u x) y

theorem Marked.rows_eq (he : f.rows u x = f.rows u y) (z : Space ι) :
    f.B u x z = f.B u y z := by rw [f.rows_eval,he,← f.rows_eval]

theorem Marked.rows_zero (he : f.rows u x = 0) (z : Space ι) :
    f.B u x z = 0 := by simp [f.rows_eval u x z,he]

variable {T t a b : ℝ*} {p : Pencil f σ T}

theorem slow_weight_mul (hT : Huge T) (ha : Slow T (t*a^2)) (hb : Slow T (t*b^2)) :
    Slow T (t*(a*b)) := by
  apply Slow.of_sq hT
  convert ha.mul hb using 1;ring

theorem Marked.quad_of_rows (hf : f.Real) (hu : StdV u) (hT : Huge T)
    (h : ∀ j, Slow T (t * (f.rows u x j)^2)) : Slow T (t * f.B u x x) := by
  obtain ⟨Q,hQ,hq⟩ := (hf.rows hu).section_exists
  rw [← Marked.rows_eq (hq x) x,f.swap',f.rows_eval,Finset.mul_sum]
  apply Slow.sum hT
  intro i _
  rw [Elim.expand,Finset.sum_mul,Finset.mul_sum]
  apply Slow.sum hT
  intro j _
  rw [mul_right_comm,← mul_assoc]
  exact (slow_weight_mul hT (h j) (h i)).mul (hT.slow (hQ (unitV_std j) i).lim)

theorem Marked.PSD.rows_of_quad (h : f.PSD u) (hf : f.Real) (hu : StdV u) (hT : Huge T)
    (ht : 0 ≤ t) (he : Slow T (t * f.B u x x)) (j : ι) :
    Slow T (t * (f.rows u x j)^2) := by
  apply (he.mul (hT.slow (hf.2 hu (unitV_std j) (unitV_std j)).lim)).of_le
    (mul_nonneg ht (sq_nonneg _))
  rw [Marked.rows_apply, f.swap' u (unitV j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.cauchy x (unitV j)) ht

def Short (T a b : ℝ*) : Prop := ∃ s, Slow T s ∧ b = a*s

theorem Short.slow (h : Short T a b) (ha : Slow T a) : Slow T b := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ha.mul hs
theorem Short.ratio (h : Short T a b) (ha : Slow T (a/t)) : Slow T (b/t) := by
  obtain ⟨s,hs,rfl⟩ := h
  rw [mul_div_right_comm]
  exact ha.mul hs
theorem Short.energy (h : Short T a b) (ha : Slow T (t*a^2)) : Slow T (t*b^2) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact slow_sq_mul ha hs

theorem Pencil.Energy.transfer (h : p.Energy x) (hf : f.Real)
    (hr : ∀ i j, Short T (f.rows (p.dir i) x j) (f.rows (p.dir i) y j)) :
    p.Energy y := by
  intro i
  apply Marked.quad_of_rows hf (p.std i) p.height
  exact fun j => (hr i j).energy <| (p.semidef i).rows_of_quad hf (p.std i) p.height
    (p.pos i).le (h i) j

#print axioms Pencil.Energy.transfer
end CubicMin
