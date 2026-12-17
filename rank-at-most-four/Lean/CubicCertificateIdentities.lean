import CubicNormCertificates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace CubicNormCertificates

noncomputable def exponent (k : Key) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k.1,k.2.1,k.2.2]

private theorem exponent_inj : Function.Injective exponent := by
  intro a b h
  have h₀ := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  have h₁ := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
  have h₂ := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

noncomputable def polynomial : Terms → MvPolynomial (Fin 3) ℤ
  | [] => 0
  | t::p => MvPolynomial.monomial (exponent t.1) t.2 + polynomial p

theorem polynomial_coeff (p : Terms) (k : Key) :
    MvPolynomial.coeff (exponent k) (polynomial p) = coeff p k := by
  induction p with
  | nil => simp [polynomial,coeff]
  | cons t p ih =>
    simp only [polynomial,MvPolynomial.coeff_add,MvPolynomial.coeff_monomial,ih,
      exponent_inj.eq_iff,coeff,List.map_cons,List.sum_cons]

theorem polynomial_eval (p : Terms) (x : Vec) : MvPolynomial.eval x (polynomial p) = total p x := by
  induction p with
  | nil => simp [polynomial,total]
  | cons t p ih =>
    rw [polynomial,map_add,MvPolynomial.eval_monomial,ih,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]
    rfl

/-- Comparing the finite coefficient lists detects every true polynomial identity over ℤ. -/
theorem Expr.equal_iff (f g : Expr) : f.equal g = true ↔ ∀ x, f.val x = g.val x := by
  refine ⟨fun h x => equal_sound h x,fun h => ?_⟩
  have he : polynomial f.expand = polynomial g.expand := MvPolynomial.funext (by
    intro x
    simpa only [polynomial_eval,Expr.expand_ok] using h x)
  apply decide_eq_true
  intro k _
  rw [←polynomial_coeff,←polynomial_coeff,he]

/-- Norm transport between two principal-ideal bases gives an executable,
coefficientwise identity. Neither division nor field arithmetic is used by the checker. -/
theorem step_of_norm {K : Type*} [Field K] (N : K →* ℚ)
    (a b : Vec → K) (n₀ n₁ : ℚ) (g f : Expr) (q : Map3) (ρ : K)
    (hn : n₁ ≠ 0) (scale : N ρ * n₀^2 = n₁)
    (old : ∀ x, N (a x) = n₀*(g.val x : ℚ))
    (new : ∀ x, N (b x) = n₁*(f.val x : ℚ))
    (transport : ∀ x, b (applyMap q x) = ρ*(a x)^2) :
    (f.sub q).equal (.mul g g) = true := by
  apply (Expr.equal_iff _ _).mpr
  intro x
  have h : n₁*(f.val (applyMap q x) : ℚ) = n₁*((g.val x : ℚ)*(g.val x : ℚ)) := by
    calc
      _ = N (b (applyMap q x)) := (new _).symm
      _ = N ρ*(n₀*(g.val x : ℚ))^2 := by rw [transport,map_mul,map_pow,old]
      _ = _ := by rw [←scale]; ring
  have v := mul_left_cancel₀ hn h
  rw [Expr.val_sub]
  change f.val (applyMap q x) = g.val x * g.val x
  exact_mod_cast v

end CubicNormCertificates
