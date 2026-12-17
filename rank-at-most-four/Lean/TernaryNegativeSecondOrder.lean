import NegativeQuadraticRay
import TernaryRationalZero

/-! The quadratic unboundedness test for the exact sparse input used by the
ternary optimizer. Its sign certificates are finite cubic-grid computations. -/
namespace TernaryNegativeSecondOrder
open CubicPolyhedra TernaryLeading TernarySecondOrder TernaryRationalZero TernarySlices
open MvPolynomial CubicOrthantReduction OrthantRayTransfer IntegerLineOptimizer

noncomputable def poly (f : Objective 3) := MvPolynomial.map (algebraMap ℚ ℝ) (asPolynomial f)

theorem degree (f : Objective 3) : (poly f).totalDegree≤3 := by
  apply le_trans _ (encoding_sound f)
  exact Finset.sup_mono (MvPolynomial.support_map_subset ..)

theorem poly_cons (c : ℚ) (m : Monomial 3) (f : Objective 3) :
    poly ((c,m)::f)=C (c:ℝ)*MvPolynomial.map (algebraMap ℚ ℝ) m.asPolynomial+poly f := by
  simp [poly,asPolynomial]

theorem samples (f : Objective 3) (x : Fin 3 → ℝ) :
    eval x (poly f)+eval (-x) (poly f)-2*eval 0 (poly f)=2*quad f x ∧
    eval (2 • x) (poly f)-3*eval x (poly f)+3*eval 0 (poly f)-eval (-x) (poly f)=6*form f x := by
  induction f with
  | nil => simp [poly,asPolynomial,quad,form]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    simp only [poly_cons,map_add,map_mul,eval_C]
    change _=2*((c:ℝ)*monQ m x+quad f x) ∧ _=6*((c:ℝ)*monH m x+form f x)
    simp only [two_smul,MvPolynomial.eval_zero] at ih
    cases m <;> simp [Monomial.asPolynomial,monQ,monH,Pi.smul_apply,two_smul] <;>
      constructor <;> first | linear_combination ih.1 | linear_combination ih.2

theorem parts (f : Objective 3) (x : Fin 3 → ℝ) :
    eval x (homogeneousComponent 2 (poly f))=quad f x ∧
    eval x (homogeneousComponent 3 (poly f))=form f x := by
  have h (t : ℝ) := NegativeLeadingRay.cubic_scale (poly f) (degree f) x t
  have h0 := h 0; have h1 := h 1; have hm := h (-1); have h2 := h 2
  norm_num at h0 h1 hm h2
  have hs := samples f x
  have ht : (2:ℕ) • x=(2:ℝ) • x := by ext i; simp [two_smul]; ring
  rw [ht] at hs
  simp only [MvPolynomial.eval_zero] at hs
  constructor <;> linarith only [h0,h1,hm,h2,hs.1,hs.2]

theorem lattice (f : Objective 3) (u : Fin 3 → ℕ) :
    eval (natVec u) (poly f)=(evaluate f (intPoint u):ℝ) := by
  induction f with
  | nil => simp [poly,asPolynomial,evaluate]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    rw [poly_cons,map_add,map_mul,eval_C,ih]
    change _=((c*m.eval (intPoint u)+evaluate f (intPoint u):ℚ):ℝ)
    cases m <;> simp [Monomial.asPolynomial,Monomial.eval,intPoint,natVec]

theorem unbounded (f : Objective 3) {x : Fin 3 → ℝ} (hx : ∀ i,0≤x i)
    (hc : form f x=0) (hq : quad f x<0) :
    Correct (evaluate f) nonneg (.unbounded : Answer (Point 3)) := by
  obtain ⟨h₂,h₃⟩ := parts f x
  have hu := NegativeQuadraticRay.polynomial_negative_quadratic (poly f) (degree f) hx (h₃.trans hc) (h₂.trans_lt hq)
  intro b; obtain ⟨z,_,hz⟩ := hu (b:ℝ)
  dsimp only at hz; rw [lattice] at hz; exact ⟨intPoint z,fun i => Int.natCast_nonneg _,by exact_mod_cast hz⟩

def flipped (f : Objective 3) : Objective 3 := f.map fun p => match p.2 with
  | .quadratic _ _ => (-p.1,p.2)
  | _ => p

theorem flip_parts (f : Objective 3) (x : Fin 3 → ℝ) :
    form (flipped f) x=form f x ∧ quad (flipped f) x= -quad f x := by
  induction f with
  | nil => simp [flipped,form,quad]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    cases m <;> simp [flipped,form,quad,monH,monQ] at ih ⊢ <;> simp [ih.1,ih.2] <;> ring

theorem grid_sign (f : Objective 3) {p : ℕ × ℕ} (hg : admissible f p) {x : Fin 3 → ℝ}
    (hx : face x) (hz : form f x=0) : 0<quad f x := by
  have hm := grid_margin (aux f p.1) hg hx
  have hD : 0<p.2 := (of_decide_eq_true hg).1
  rw [aux_formula,hz,mul_zero,zero_add] at hm
  have hp : (0:ℝ)<1/(p.2:ℝ) := by positivity
  exact pos_of_mul_pos_right (hp.trans_le hm) (face_sum_pos hx).le

end TernaryNegativeSecondOrder
