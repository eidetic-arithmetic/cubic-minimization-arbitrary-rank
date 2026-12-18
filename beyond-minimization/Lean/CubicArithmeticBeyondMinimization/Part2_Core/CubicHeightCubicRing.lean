import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSize

/-! Archimedean size and separation in the real cubic ring. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


theorem at_prod (x y : Trip) (R : Roots) :
    atRoot (Trip.prod x y) R.r = atRoot x R.r * atRoot y R.r := by
  simp only [Trip.prod,atRoot]
  push_cast
  linear_combination
    -(x.b*y.c+x.c*y.b+x.c*y.c*R.r) * R.er

namespace Bounded

variable {R : Roots} {M N a b : ℝ}

theorem neg (h : Bounded R M a) : Bounded R M (-a) := by
  obtain ⟨x,rfl,hx⟩ := h
  refine ⟨_,?_,hx.neg⟩
  simp only [atRoot]
  push_cast
  ring

theorem add (h : Bounded R M a) (k : Bounded R N b) : Bounded R (M+N) (a+b) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  refine ⟨_,?_,hx.add hy⟩
  simp only [atRoot]
  push_cast
  ring

theorem sub (h : Bounded R M a) (k : Bounded R N b) : Bounded R (M+N) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Bounded R M a) (k : Bounded R N b) : Bounded R (5*M*N) (a*b) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  exact ⟨_,at_prod x y R,hx.prod hy⟩

theorem mono (h : Bounded R M a) (hk : M ≤ N) : Bounded R N a := by
  obtain ⟨x,hx,hb⟩ := h
  exact ⟨x,hx,hb.mono hk⟩

theorem upper (h : Bounded R M a) : |a| ≤ 5*M := by
  obtain ⟨x,rfl,hx⟩ := h
  exact hx.eval R

private theorem prod_bound {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |u*v| ≤ M^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

private theorem trace_bound {x : Trip} (hx : Small x M) :
    |(traceA x:ℝ)| ≤ 5*M ∧ |(quadA x:ℝ)| ≤ 12*M^2 := by
  have h1 := prod_bound hx.1 hx.1
  have h2 := prod_bound hx.1 hx.2.2
  have h3 := prod_bound hx.2.1 hx.2.1
  have h4 := prod_bound hx.2.1 hx.2.2
  have h5 := prod_bound hx.2.2 hx.2.2
  unfold traceA quadA
  push_cast
  simp only [Small,abs_le] at *
  split_ands <;> linarith

theorem separated (h : Bounded R M a) (ha : a ≠ 0) :
    1 ≤ |a| * (64*M^2) := by
  obtain ⟨x,rfl,hx⟩ := h
  have hn : x.norm ≠ 0 := by
    intro hzero
    obtain ⟨ha',hb',hc'⟩ := norm_zero x.a x.b x.c hzero
    exact ha (by simp only [atRoot,ha',hb',hc']; norm_num)
  have hn' : (1:ℝ) ≤ |(x.norm:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |x.norm| by have := abs_pos.mpr hn; omega)
  let t := atRoot x R.r
  have hval := hx.eval R
  obtain ⟨htr,hq⟩ := trace_bound hx
  have h1 := prod_bound hval hval
  have h2 := prod_bound htr hval
  have h3 : |t^2-(traceA x:ℝ)*t+quadA x| ≤ 64*M^2 := by
    unfold t
    simp only [abs_le] at h1 h2 hq ⊢
    constructor <;> linarith [sq_nonneg M]
  have e : (x.norm:ℝ) = t*(t^2-(traceA x:ℝ)*t+quadA x) := by
    unfold t
    linarith [char_a R x]
  rw [e,abs_mul] at hn'
  exact hn'.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

end Bounded

end CubicMin.Height
