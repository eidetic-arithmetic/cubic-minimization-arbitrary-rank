import Mathlib.Data.Nat.Size
import CubicTranslationHeight
import CubicOrthantReduction
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Reverse

namespace CubicCellBitBounds
open Matrix Polynomial
variable {n : ℕ}

/-- A rowwise Leibniz bound costs the sum of the row widths only once. -/
theorem det_rows (A : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℕ)
    (bound : ∀ i j,|A i j|≤(2:ℤ)^s i) :
    |A.det|≤(n.factorial:ℤ)*2^(∑ i,s i) := by
  have prod (σ : Equiv.Perm (Fin n)) :
      |∏ i,A (σ i) i|≤(2:ℤ)^(∑ i,s i) := by
    rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ i,(2:ℤ)^s (σ i) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => bound _ _)
      _ = _ := Equiv.prod_comp σ (fun i => (2:ℤ)^s i)
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |(↑(Equiv.Perm.sign σ):ℤ)*∏ i,A (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n),(2:ℤ)^(∑ i,s i) := by
      apply Finset.sum_le_sum; intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using prod σ
    _ = _ := by simp [Fintype.card_perm]

theorem cramer_rows (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (s : Fin n → ℕ)
    (ha : ∀ i j,|A i j|≤(2:ℤ)^s i) (hb : ∀ i,|b i|≤(2:ℤ)^s i) :
    (∀ j,|A.cramer b j|≤(n.factorial:ℤ)*2^(∑ i,s i)) ∧ A.mulVec (A.cramer b)=A.det • b := by
  refine ⟨fun j => ?_,Matrix.mulVec_cramer A b⟩
  rw [Matrix.cramer_apply]; apply det_rows; intro i k
  rw [Matrix.updateCol_apply]; split <;> first | apply ha | apply hb

theorem minor_bits (A : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℕ)
    (bound : ∀ i j,|A i j|≤(2:ℤ)^s i) :
    |A.det|≤(2:ℤ)^(n.size*n+∑ i,s i) := by
  have le : n.factorial≤2^(n.size*n) := by
    rw [pow_mul]; exact n.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.lt_size_self n).le n)
  rw [pow_add]
  exact (det_rows A s bound).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity))

open CubicPolyhedra CubicOrthantReduction IntegerMonoidCover RationalProjection

/-- The certificate can use an anchor and recession generators checked directly
against the input rows. Checking membership in a precomputed cover is unnecessary. -/
theorem chart_feasible (A : List (Inequality n)) (c : Cell n)
    (anchor : inPoly A (rational c.anchor))
    (rays : ∀ v∈c.rays,RationalProjection.inRec A (rational v)) (z : Fin c.rays.length → ℕ) :
    inPoly A (rational (param c.anchor c.rays z)) := by
  intro r hr
  have h : (∑ i,r.coeff i * ((param c.anchor c.rays z i:ℤ):ℚ))=
      (∑ i,r.coeff i*(c.anchor i:ℚ))+∑ j,(z j:ℚ)*RationalProjection.dot r.coeff (rational (c.rays.get j)) := by
    simp only [param_sum,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,RationalProjection.dot,rational]
    congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _; ring
  change (∑ i,r.coeff i * ((param c.anchor c.rays z i:ℤ):ℚ))≤_
  rw [h]; apply (add_le_of_nonpos_right _).trans (anchor r hr)
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (rays _ (List.get_mem _ j) r hr)

/-- Bound each uncollected sparse coefficient under the actual cell pullback. The
list expansion costs at most three bounded coordinate factors per input monomial. -/
theorem pullback_coeff (c : Cell n) (f : Objective n) (H D : ℚ) (hh : 0≤H) (hd : 1≤D)
    (coeff : ∀ p∈f,|p.1|≤H) (anchor : ∀ i,|(c.anchor i:ℚ)|≤D)
    (rays : ∀ j i,|((c.rays.get j) i:ℚ)|≤D) :
    ∀ p∈pullback c f,|p.1|≤H*D^3 := by
  have dn : 0≤D := zero_le_one.trans hd
  have fac (i) : ∀ a∈factors c i,|a.1|≤D := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · exact anchor i
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm; exact rays j i
  have un : ∀ a∈unitFactor c.rays.length,|a.1|≤D := by simp [unitFactor,hd]
  have expand (b : ℚ) (hb : |b|≤H) (a e g : List (Factor c.rays.length))
      (ha : ∀ v∈a,|v.1|≤D) (he : ∀ v∈e,|v.1|≤D) (hg : ∀ v∈g,|v.1|≤D) :
      ∀ p∈expand3 b a e g,|p.1|≤H*D^3 := by
    intro p hp
    obtain ⟨i,hi,j,hj,k,hk,rfl⟩ : ∃ i∈a,∃ j∈e,∃ k∈g,(b*i.1*j.1*k.1,term i.2 j.2 k.2)=p := by
      simpa [expand3,List.mem_flatMap,List.mem_map] using hp
    simp only [abs_mul]
    convert mul_le_mul (mul_le_mul (mul_le_mul hb (ha i hi) (abs_nonneg _) hh)
      (he j hj) (abs_nonneg _) (mul_nonneg hh dn)) (hg k hk) (abs_nonneg _) (by positivity) using 1 <;> ring
  intro p hp; obtain ⟨⟨b,m⟩,hm,ht⟩ := List.mem_flatMap.mp hp; have hb := coeff _ hm
  cases m with
  | constant =>
    obtain rfl := List.mem_singleton.mp ht
    exact hb.trans (le_mul_of_one_le_right hh (one_le_pow₀ hd))
  | linear i => exact expand b hb _ _ _ (fac i) un un _ ht
  | quadratic i j => exact expand b hb _ _ _ (fac i) (fac j) un _ ht
  | cubic i j k => exact expand b hb _ _ _ (fac i) (fac j) (fac k) _ ht

/-- Cauchy applied in both affine charts, including polynomials whose constant term is zero. -/
theorem root_bounds (p : ℝ[X]) (hp : p≠0) (x : ℝ) (hx : p.IsRoot x) (xn : x≠0) :
    (p.reverse.cauchyBound:ℝ)⁻¹ < |x| ∧ |x|<(p.cauchyBound:ℝ) := by
  letI := invertibleOfNonzero xn
  have h := (eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x p).mpr (by simpa using hx)
  have hr : p.reverse.IsRoot x⁻¹ := by simpa [Polynomial.IsRoot,invOf_eq_inv] using h
  have hl := hr.norm_lt_cauchyBound (fun e => hp (reverse_eq_zero.mp e))
  have hu := hx.norm_lt_cauchyBound hp
  have hl' : |x|⁻¹<(p.reverse.cauchyBound:ℝ) := by simpa [← NNReal.coe_lt_coe,Real.norm_eq_abs] using hl
  exact ⟨(inv_lt_comm₀ (by exact_mod_cast zero_lt_one.trans_le (one_le_cauchyBound p.reverse)) (abs_pos.mpr xn)).mpr hl',
    by simpa [← NNReal.coe_lt_coe,Real.norm_eq_abs] using hu⟩

end CubicCellBitBounds

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicCellBitBounds.det_rows,
    `CubicCellBitBounds.cramer_rows,
    `CubicCellBitBounds.minor_bits,
    `CubicCellBitBounds.chart_feasible,
    `CubicCellBitBounds.pullback_coeff,
    `CubicCellBitBounds.root_bounds]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
