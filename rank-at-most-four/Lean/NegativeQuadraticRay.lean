import CubicRay
import NegativeLeadingRay
import CubicPolynomialEncoding

/-! The second preliminary test in Section 2. At a cubic zero with negative
quadratic value, round each coordinate according to the sign of its cubic
first variation. The quadratic coefficient in the ray expansion does not
increase. The retained error lies in a fixed compact box. -/
namespace NegativeQuadraticRay
open CubicRay OrthantRayTransfer Filter
open scoped BigOperators
abbrev Vec (n : ℕ) := Fin n → ℝ

def axis {n : ℕ} (j : Fin n) : Vec n := fun i => if j=i then 1 else 0

theorem coordinates {n : ℕ} (x : Vec n) : ∑ j,x j • axis j=x := by
  ext i
  simp [axis,Finset.sum_apply,Pi.smul_apply,mul_ite]

theorem continuous_eval {n : ℕ} (F : Data (Vec n)) : Continuous F.eval := by
  have e : (fun x => MvPolynomial.eval x (F.coordinatePolynomial axis))=F.eval := by
    funext x
    rw [F.coordinatePolynomial_eval,coordinates]
  rw [← e]
  exact MvPolynomial.continuous_eval _

theorem continuous_slope {n : ℕ} (F : Data (Vec n)) (d : Vec n) :
    Continuous (fun x => F.slope x d) := by
  have e : (fun x => F.slope x d) =
      (fun x => (F.eval (x+d)-F.eval (x-d))/2-F.cubic d d d) := by
    funext x
    have hp := F.expand x d 1
    have hm := F.expand x d (-1)
    simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at hp hm
    linarith
  rw [e]
  exact ((((continuous_eval F).comp (continuous_id.add continuous_const)).sub
    ((continuous_eval F).comp (continuous_id.sub continuous_const))).div_const 2).sub continuous_const

/-- Choose a nonnegative integer adjacent to x which makes the signed
first-order error nonpositive. -/
noncomputable def round (g x : ℝ) : ℕ := if 0≤g then ⌊x⌋₊ else ⌈x⌉₊

theorem round_spec (g x : ℝ) (hx : 0≤x) : -1≤(round g x:ℝ)-x ∧
    (round g x:ℝ)-x≤1 ∧ g*((round g x:ℝ)-x)≤0 := by
  unfold round
  split <;> rename_i h
  · have h₁ := Nat.floor_le hx
    have h₂ := Nat.lt_floor_add_one x
    exact ⟨by linarith,by linarith,mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩
  · have h₁ := Nat.le_ceil x
    have h₂ := Nat.ceil_lt_add_one hx
    exact ⟨by linarith,by linarith,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by linarith)⟩

noncomputable def rounded {n : ℕ} (F : Data (Vec n)) (d : Vec n) (m : ℕ) : Fin n → ℕ :=
  fun i => round (F.cubic d d (axis i)) ((m:ℝ)*d i)

noncomputable def errorVec {n : ℕ} (F : Data (Vec n)) (d : Vec n) (m : ℕ) : Vec n :=
  natVec (rounded F d m) - (m:ℝ) • d

theorem error_spec {n : ℕ} (F : Data (Vec n)) {d : Vec n} (hd : ∀ i,0≤d i) (m : ℕ) :
    errorVec F d m ∈ Set.Icc (fun _ => -1) (fun _ => 1) ∧
    F.cubic d d (errorVec F d m) ≤ 0 := by
  have h (i : Fin n) := round_spec (F.cubic d d (axis i)) ((m:ℝ)*d i)
    (mul_nonneg (Nat.cast_nonneg _) (hd i))
  refine ⟨⟨fun i => (h i).1,fun i => (h i).2.1⟩,?_⟩
  rw [← coordinates (errorVec F d m),map_sum]
  apply Finset.sum_nonpos
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  exact (h i).2.2

/-- Uniform perturbation bound. The signed rounding works for every real
cubic in polar form, including forms with non-copositive leading part. -/
theorem cost_bound {n : ℕ} (F : Data (Vec n)) {d : Vec n}
    (hd : ∀ i,0≤d i) (hc : F.cubic d d d=0) :
    ∃ M : ℝ,∀ m : ℕ,F.eval (natVec (rounded F d m)) ≤
      M+(m:ℝ)*M+(m:ℝ)^2*F.quadratic d d := by
  let K := Set.Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => (1:ℝ))
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨A,hA⟩ := hK.bddAbove_image (continuous_eval F).continuousOn
  obtain ⟨B,hB⟩ := hK.bddAbove_image (continuous_slope F d).continuousOn
  refine ⟨max A B,fun m => ?_⟩
  let e := errorVec F d m
  have hh := error_spec F hd m
  have hconst : F.eval e ≤ max A B := (hA ⟨e,hh.1,rfl⟩).trans (le_max_left ..)
  have hslope : F.slope e d ≤ max A B := (hB ⟨e,hh.1,rfl⟩).trans (le_max_right ..)
  have hsecond : F.second e d ≤ F.quadratic d d := by
    dsimp only [Data.second]; have hh' : F.cubic d d e ≤ 0 := hh.2; linarith
  have he : e+(m:ℝ) • d = natVec (rounded F d m) := by simp [e,errorVec]
  rw [← he,F.expand,hc,mul_zero,add_zero]
  gcongr

theorem quadratic_tendsto (M q : ℝ) (hq : q<0) :
    Tendsto (fun t : ℝ => M+t*M+t^2*q) atTop atBot := by
  let p : Polynomial ℝ := Polynomial.C M + Polynomial.C M * Polynomial.X +
    Polynomial.C q * Polynomial.X ^ 2
  have hd : p.natDegree=2 := by dsimp [p]; compute_degree!; exact ne_of_lt hq
  have hlead : p.leadingCoeff=q := by
    rw [Polynomial.leadingCoeff,hd]; simp [p,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  have hdeg : 0<p.degree := by
    have hn : p≠0 := by intro hz; rw [hz] at hd; simp at hd
    rw [Polynomial.degree_eq_natDegree hn,hd]; decide
  have h := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg (by rw [hlead]; exact hq.le)
  convert h using 1
  funext t
  change _ = Polynomial.eval t p
  simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

/-- A zero cubic and a strictly negative quadratic coefficient in a real
orthant direction imply integer unboundedness in arbitrary dimension. -/
theorem negative_quadratic_direction {n : ℕ} (F : Data (Vec n)) {d : Vec n}
    (hd : ∀ i,0≤d i) (hc : F.cubic d d d=0) (hq : F.quadratic d d<0) :
    Tendsto (fun m : ℕ => F.eval (natVec (rounded F d m))) atTop atBot ∧
    Unbounded (fun w => F.eval (natVec w)) (fun _ => True) := by
  obtain ⟨M,h⟩ := cost_bound F hd hc
  have ht := (quadratic_tendsto M _ hq).comp tendsto_natCast_atTop_atTop
  have hz := tendsto_atBot_mono h ht
  refine ⟨hz,fun b => ?_⟩
  obtain ⟨m,hm⟩ := (hz.eventually_lt_atBot b).exists
  exact ⟨rounded F d m,trivial,hm⟩

/-! Translation from the polynomial input to the polar-form source theorem. -/
open CubicPolyhedra MvPolynomial

private noncomputable def zeroData (n : ℕ) : Data (Vec n) where
  cubic := 0
  swap₁₂ := by intros; rfl
  swap₂₃ := by intros; rfl
  quadratic := 0
  swapQ := by intros; rfl
  linear := 0
  constant := 0

private noncomputable def proj {n : ℕ} (i : Fin n) : Vec n →ₗ[ℝ] ℝ := LinearMap.proj i
private noncomputable def prod2 {n : ℕ} (i j : Fin n) := (proj i).smulRight (proj j)
private noncomputable def prod3 {n : ℕ} (i j k : Fin n) := (proj i).smulRight (prod2 j k)

private noncomputable def sym2 {n : ℕ} (i j : Fin n) :=
  (1/2:ℝ) • (prod2 i j+prod2 j i)
private noncomputable def sym3 {n : ℕ} (i j k : Fin n) :=
  (1/6:ℝ) • (prod3 i j k+prod3 j k i+prod3 k i j+prod3 k j i+prod3 j i k+prod3 i k j)

private noncomputable def termData {n : ℕ} : Monomial n → Data (Vec n)
  | .constant => {zeroData n with constant := 1}
  | .linear i => {zeroData n with linear := proj i}
  | .quadratic i j =>
    {zeroData n with
      quadratic := sym2 i j
      swapQ := by intros; simp [sym2,prod2,proj]; ring}
  | .cubic i j k =>
    {zeroData n with
      cubic := sym3 i j k
      swap₁₂ := by intros; simp [sym3,prod3,prod2,proj]; ring
      swap₂₃ := by intros; simp [sym3,prod3,prod2,proj]; ring}

private theorem term_eval {n : ℕ} (m : Monomial n) (x : Vec n) :
    (termData m).eval x = eval x (MvPolynomial.map (algebraMap ℚ ℝ) m.asPolynomial) := by
  cases m <;> simp [termData,zeroData,Data.eval,Monomial.asPolynomial,proj,prod2,prod3,sym2,sym3] <;> ring

private noncomputable def addScaled {n : ℕ} (a : ℝ) (F G : Data (Vec n)) : Data (Vec n) where
  cubic := a • F.cubic + G.cubic
  swap₁₂ x y z := by simp only [LinearMap.add_apply,LinearMap.smul_apply,F.swap₁₂ x y z,G.swap₁₂ x y z]
  swap₂₃ x y z := by simp only [LinearMap.add_apply,LinearMap.smul_apply,F.swap₂₃ x y z,G.swap₂₃ x y z]
  quadratic := a • F.quadratic + G.quadratic
  swapQ x y := by simp only [LinearMap.add_apply,LinearMap.smul_apply,F.swapQ x y,G.swapQ x y]
  linear := a • F.linear + G.linear
  constant := a*F.constant+G.constant

private theorem addScaled_eval {n : ℕ} (a : ℝ) (F G : Data (Vec n)) (x : Vec n) :
    (addScaled a F G).eval x=a*F.eval x+G.eval x := by simp [Data.eval,addScaled]; ring

/-- Every real multivariate polynomial of degree at most three has the polar
data used above, with evaluation equality on the entire real ambient space. -/
theorem exists_data {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3) :
    ∃ F : Data (Vec n), ∀ x,F.eval x=eval x p := by
  classical
  have build (s : Finset (Fin n →₀ ℕ)) (hs : s⊆p.support) :
      ∃ F : Data (Vec n),∀ x,F.eval x=eval x (∑ k∈s,monomial k (coeff k p)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨zeroData _,by simp [Data.eval,zeroData]⟩
    | @insert k s hk ih =>
      have hk' : k∈p.support := hs (Finset.mem_insert_self ..)
      obtain ⟨G,hG⟩ := ih (Finset.Subset.trans (Finset.subset_insert ..) hs)
      obtain ⟨m,hm⟩ := monomial_encoding k ((le_totalDegree hk').trans hp)
      have hm' : MvPolynomial.map (algebraMap ℚ ℝ) m.asPolynomial = monomial k (1:ℝ) := by
        rw [hm,map_monomial,map_one]
      refine ⟨addScaled (coeff k p) (termData m) G,fun x => ?_⟩
      rw [addScaled_eval,term_eval,hm',hG,Finset.sum_insert hk,map_add]
      simp [eval_monomial]
  simpa only [support_sum_monomial_coeff] using build p.support (Finset.Subset.refl _)

theorem identify_parts {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    (F : Data (Vec n)) (he : ∀ x,F.eval x=eval x p) (d : Vec n) :
    F.cubic d d d=eval d (homogeneousComponent 3 p) ∧
    F.quadratic d d=eval d (homogeneousComponent 2 p) := by
  have h (t : ℝ) := he (t • d)
  simp only [Data.eval,map_smul,LinearMap.smul_apply,smul_eq_mul,NegativeLeadingRay.cubic_scale p hp] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hm := h (-1)
  norm_num at h0 h1 h2 hm
  constructor <;> linarith

/-- Section 2's second preliminary unboundedness test for the actual input
polynomial and its Mathlib homogeneous components; no auxiliary forms required. -/
theorem polynomial_negative_quadratic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    {d : Vec n} (hd : ∀ i,0≤d i)
    (hc : eval d (homogeneousComponent 3 p)=0) (hq : eval d (homogeneousComponent 2 p)<0) :
    Unbounded (fun w => eval (natVec w) p) (fun _ => True) := by
  obtain ⟨F,he⟩ := exists_data p hp
  obtain ⟨h₃,h₂⟩ := identify_parts p hp F he d
  have h := (negative_quadratic_direction F hd (h₃.trans hc) (h₂.trans_lt hq)).2
  simpa only [he] using h

end NegativeQuadraticRay
