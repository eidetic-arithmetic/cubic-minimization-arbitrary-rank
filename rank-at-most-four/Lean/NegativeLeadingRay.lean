import OrthantRayTransfer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Logic.Encodable.Pi

/-! The first preliminary unboundedness test of Section 2, on an arbitrary
integer orthant. A strict negative direction for the homogeneous cubic part
yields a descending ray consisting, at integer parameter values, of lattice
points. The coefficients of the polynomial may be any real numbers. -/
namespace NegativeLeadingRay
open MvPolynomial Finset Filter
open OneRecessionDirection OrthantRayTransfer

theorem homogeneous_scale {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) (h : p.IsHomogeneous k)
    (s : ℝ) (x : Fin n → ℝ) : eval (s • x) p = s^k * eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum,eval_monomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hw : m.support.sum m = k := by
    simpa only [Finsupp.weight_apply,Pi.one_apply,smul_eq_mul,mul_one,Finsupp.sum]
      using h (mem_support_iff.mp hm)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hw]
  ring

theorem rational_negative {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ i,0 ≤ d i) (h : eval d p < 0) :
    ∃ q : Fin n → ℚ, (∀ i,0≤q i) ∧ eval (fun i => (q i:ℝ)) p < 0 := by
  let U : Set (Fin n → ℝ) := {x | eval (fun i => (x i)^2) p < 0}
  have ho : IsOpen U := by
    apply isOpen_lt _ continuous_const
    apply p.continuous_eval.comp
    exact continuous_pi (fun i => (continuous_apply i).pow 2)
  have hn : U.Nonempty := by
    refine ⟨fun i => Real.sqrt (d i),?_⟩
    change eval (fun i => (Real.sqrt (d i))^2) p < 0
    simpa only [Real.sq_sqrt (hd _)] using h
  have hDense : DenseRange (Pi.map (fun _ : Fin n => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hDense.exists_mem_open ho hn
  refine ⟨fun i => (q i)^2,fun _ => sq_nonneg _,?_⟩
  simpa only [U,Set.mem_setOf_eq,Pi.map_apply,Rat.cast_pow] using hq

theorem integer_negative {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 3)
    {d : Fin n → ℝ} (hd : ∀ i,0 ≤ d i) (h : eval d p < 0) :
    ∃ v : Fin n → ℕ,v≠0 ∧ eval (natVec v) p < 0 := by
  obtain ⟨q,hq,hs⟩ := rational_negative p hd h
  have hD : 0 < denominator q := Finset.prod_pos (fun i _ => (q i).den_pos)
  let v : Fin n → ℕ := fun i => (integral q i).toNat
  have hv (i : Fin n) : 0 ≤ integral q i := by
    have hz := integral_eq q i
    have ht : 0 ≤ (integral q i : ℚ) := hz ▸ mul_nonneg (hq i) (by positivity)
    exact_mod_cast ht
  have he : natVec v = (denominator q:ℝ) • (fun i => (q i:ℝ)) := by
    funext i
    change (((integral q i).toNat:ℕ):ℝ) = (denominator q:ℝ)*(q i:ℝ)
    have hz := integral_eq q i
    rw [mul_comm] at hz
    calc
      _ = ((integral q i:ℤ):ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (hv i))
      _ = _ := by exact_mod_cast hz
  have hneg : eval (natVec v) p < 0 := by
    rw [he,homogeneous_scale p hp]
    exact mul_neg_of_pos_of_neg (pow_pos (by exact_mod_cast hD) _) hs
  refine ⟨v,?_,hneg⟩
  intro hz
  have hz' : natVec v = (0:ℝ) • (fun _ : Fin n => (0:ℝ)) := by rw [hz]; ext i; simp [natVec]
  rw [hz',homogeneous_scale p hp] at hneg
  norm_num at hneg

theorem cubic_decomposition {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 3) :
    p = ∑ i ∈ Finset.range 4, homogeneousComponent i p := by
  rw [← sum_homogeneousComponent p] at ⊢
  conv_rhs => simp only [sum_homogeneousComponent]
  exact Finset.sum_subset (Finset.range_mono (by omega)) (by
    intro i hi hni
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range,not_lt] at hni
    omega)

theorem cubic_scale {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 3)
    (x : Fin n → ℝ) (t : ℝ) :
    eval (t • x) p =
    eval x (homogeneousComponent 0 p) + t*eval x (homogeneousComponent 1 p) +
    t^2*eval x (homogeneousComponent 2 p) + t^3*eval x (homogeneousComponent 3 p) := by
  conv_lhs => rw [cubic_decomposition p hp]
  rw [map_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  simp only [homogeneous_scale _ (homogeneousComponent_isHomogeneous ..),pow_zero,pow_one,one_mul]

theorem cubic_tendsto (a b c e : ℝ) (he : e<0) :
    Tendsto (fun t : ℝ => a+t*b+t^2*c+t^3*e) atTop atBot := by
  let p : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X ^ 3
  have hd : p.natDegree=3 := by
    dsimp [p]; compute_degree!; exact ne_of_lt he
  have hlead : p.leadingCoeff = e := by
    rw [Polynomial.leadingCoeff,hd]
    simp [p,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  have hdeg : 0 < p.degree := by
    have hn : p≠0 := by intro hz; rw [hz] at hd; simp at hd
    rw [Polynomial.degree_eq_natDegree hn,hd]; decide
  have h := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg (by rw [hlead]; exact he.le)
  convert h using 1
  funext t
  change _ = Polynomial.eval t p
  simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem ray_limits {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    (v : Fin n → ℕ) (hn : eval (natVec v) (homogeneousComponent 3 p)<0) :
    Tendsto (fun t : ℝ => eval (t • natVec v) p) atTop atBot ∧
    Tendsto (fun m : ℕ => eval (natVec (fun i => m*v i)) p) atTop atBot := by
  have ht : Tendsto (fun t : ℝ => eval (t • natVec v) p) atTop atBot := by
    simpa only [cubic_scale p hp] using cubic_tendsto
      (eval (natVec v) (homogeneousComponent 0 p)) (eval (natVec v) (homogeneousComponent 1 p))
      (eval (natVec v) (homogeneousComponent 2 p)) _ hn
  refine ⟨ht,?_⟩
  convert ht.comp tendsto_natCast_atTop_atTop using 1
  funext m
  have hvv : natVec (fun i => m*v i) = (m:ℝ) • natVec v := by
    ext i
    simp [natVec]
  change eval _ p = eval _ p
  rw [hvv]

theorem negative_leading_ray {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    {d : Fin n → ℝ} (hd : ∀ i, 0≤d i) (h : eval d (homogeneousComponent 3 p) < 0) :
    ∃ v : Fin n → ℕ, v≠0 ∧ eval (natVec v) (homogeneousComponent 3 p) < 0 ∧
      Tendsto (fun t : ℝ => eval (t • natVec v) p) atTop atBot ∧
      Tendsto (fun m : ℕ => eval (natVec (fun i => m * v i)) p) atTop atBot := by
  obtain ⟨v,hv,hn⟩ := integer_negative _ (homogeneousComponent_isHomogeneous ..) hd h
  exact ⟨v,hv,hn,ray_limits p hp v hn⟩

theorem negative_leading_unbounded {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    {d : Fin n → ℝ} (hd : ∀ i,0≤d i) (h : eval d (homogeneousComponent 3 p)<0) :
    Unbounded (fun w => eval (natVec w) p) (fun _ => True) := by
  obtain ⟨v,_,_,_,hv⟩ := negative_leading_ray p hp hd h
  intro B
  obtain ⟨m,hm⟩ := (hv.eventually_lt_atBot B).exists
  exact ⟨fun i => m*v i,trivial,hm⟩

/-- A terminating search in the affirmative branch. Its only executable
input is the sign comparison on integral vectors. The proof of an initially
negative real direction and the semantic correctness of the comparison
are erased at runtime. -/
def search {n : ℕ} (test : (Fin n → ℕ) → Bool)
    (existsPass : ∃ v : Fin n → ℕ,v≠0 ∧ test v=true) : Fin n → ℕ :=
  Encodable.choose existsPass

theorem search_spec {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree≤3)
    (test : (Fin n → ℕ) → Bool)
    (htest : ∀ v,test v=true ↔ eval (natVec v) (homogeneousComponent 3 p)<0)
    (existsPass : ∃ v : Fin n → ℕ,v≠0 ∧ test v=true) :
    let v := search test existsPass
    v≠0 ∧ Tendsto (fun t : ℝ => eval (t • natVec v) p) atTop atBot ∧
      Tendsto (fun m : ℕ => eval (natVec (fun i => m*v i)) p) atTop atBot := by
  have h := Encodable.choose_spec existsPass
  exact ⟨h.1,ray_limits p hp _ ((htest _).1 h.2)⟩

theorem search_terminates {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (test : (Fin n → ℕ) → Bool)
    (htest : ∀ v,test v=true ↔ eval (natVec v) (homogeneousComponent 3 p)<0)
    {d : Fin n → ℝ} (hd : ∀ i,0≤d i) (h : eval d (homogeneousComponent 3 p)<0) :
    ∃ v : Fin n → ℕ,v≠0 ∧ test v=true := by
  obtain ⟨v,hv,hn⟩ := integer_negative _ (homogeneousComponent_isHomogeneous ..) hd h
  exact ⟨v,hv,(htest _).2 hn⟩

end NegativeLeadingRay
