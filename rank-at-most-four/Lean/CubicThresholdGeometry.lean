import RankThreePaper
import Mathlib.Data.Nat.Size

namespace CubicThresholdGeometry

open CubicPolyhedra IntegerLineOptimizer RationalProjection
open Filter Topology

/-- Threshold decision on the original data. -/
def threshold {n : ℕ} (f : Objective n) (A : List (Inequality n)) (t : ℚ) : Bool :=
  match RankThreeMinimum.solve f A with
  | .empty => false
  | .unbounded => true
  | .minimum x => decide (evaluate f x ≤ t)

theorem threshold_iff {n : ℕ} (f : Objective n) (A : List (Inequality n)) (t : ℚ)
    (hr : OneRecessionDirection.rank A ≤ 3) :
    threshold f A t = true ↔ ∃ x, inPoly A (rational x) ∧ evaluate f x ≤ t := by
  have H := RankThreeMinimum.solve_correct f A hr
  cases he : RankThreeMinimum.solve f A with
  | empty =>
    rw [he] at H
    simp only [threshold,he,Bool.false_eq_true,false_iff]
    rintro ⟨x,hx,_⟩; exact H x hx
  | unbounded =>
    rw [he] at H
    obtain ⟨x,hx,hf⟩ := H t
    simp only [threshold,he,true_iff]
    exact ⟨x,hx,hf.le⟩
  | minimum y =>
    rw [he] at H
    simp only [threshold,he,decide_eq_true_eq]
    exact ⟨fun hy => ⟨y,H.1,hy⟩,fun ⟨x,hx,h⟩ => (H.2 x hx).trans h⟩

theorem bits_of_power_bound {H L k T : ℕ} (hH : H ≤ 2^L) (hT : T ≤ H^k) :
    T.size ≤ L*k+1 := by
  apply Nat.size_le.mpr
  have h : T ≤ 2^(L*k) := by rw [pow_mul]; exact hT.trans (Nat.pow_le_pow_left hH k)
  have hp : 0 < (2:ℕ)^(L*k) := by positivity
  rw [pow_succ]
  omega

/-- A uniform coercivity inequality after the shift at the complex place. -/
theorem drift_lower {κ S z M γ B f : ℝ} (hk : 0 < κ) (hS : 1 ≤ S)
    (hf : κ*S*z^2 - M*z + γ*S-B ≤ f) :
    γ*S-B-M^2/(4*κ) ≤ f := by
  have hA : 0 ≤ κ*(S-1)*z^2 := mul_nonneg (mul_nonneg hk.le (by linarith)) (sq_nonneg _)
  have hB : -(M^2/(4*κ)) ≤ κ*z^2-M*z := by
    rw [← neg_div,div_le_iff₀ (by positivity : 0 < 4*κ)]
    nlinarith only [sq_nonneg (2*κ*z-M)]
  linarith only [hf,hA,hB]

theorem drift_cutoff {κ S z M γ B f t : ℝ} (hk : 0 < κ) (hg : 0 < γ)
    (hS : 1 ≤ S) (hf : κ*S*z^2 - M*z + γ*S-B ≤ f) (ht : f ≤ t) :
    S ≤ (t+B+M^2/(4*κ))/γ := by
  apply (le_div_iff₀ hg).2
  linarith only [drift_lower hk hS hf,ht]

/-- The inverse observation map takes a growing positive real embedding and
a contracting complex embedding eventually inside every translated orthant. -/
theorem eventually_in_orthant (E : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ))
    {a s : ℝ} {t v : ℂ} (ha : 1 < a) (hs : 0 < s) (ht : ‖t‖ < 1)
    (hd : ∀ i, 0 < E (1,0) i) (origin : Fin 3 → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ i, origin i ≤ E (a^k*s,t^k*v) i := by
  apply Filter.eventually_all.2
  intro i
  have hreal := (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const (mul_pos hs (hd i))
  have hc : Tendsto (fun n : ℕ => t^n*v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).mul_const v
  have hfun : Continuous (fun z : ℂ => E (0,z) i) := by fun_prop
  have herr := hfun.continuousAt.tendsto.comp hc
  have H := hreal.atTop_add herr
  have eqn (k : ℕ) : E (a^k*s,t^k*v) i = a^k*(s*E (1,0) i) + E (0,t^k*v) i := by
    have eq : (a^k*s,t^k*v) = (a^k*s) • ((1,0) : ℝ × ℂ) + (0,t^k*v) := by
      ext <;> simp
    rw [eq,map_add,map_smul]
    change (a^k*s)*(E (1,0) i) + E (0,t^k*v) i = _
    ring
  filter_upwards [H.eventually_ge_atTop (origin i)] with k hk
  exact (eqn k).symm ▸ hk

abbrev ZVec := Fin 3 → ℤ
abbrev nonnegative (x : ZVec) := ∀ i, 0 ≤ x i

/-- Data of a translated norm in lattice coordinates. The action is the
congruence-preserving expanding unit of the cubic-field construction. -/
structure NormOrbit where
  embed : ZVec → ℝ × ℂ
  inv : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ)
  shift : Fin 3 → ℝ
  recover : ∀ x i, inv (embed x) i = (x i : ℝ) + shift i
  axis : ∀ i, 0 < inv (1,0) i
  norm : ZVec → ℤ
  positive : ∀ x, 0 < norm x ↔ 0 < (embed x).1
  unit : ZVec → ZVec
  a : ℝ
  t : ℂ
  expands : 1 < a
  contracts : ‖t‖ < 1
  action : ∀ x, embed (unit x) = (a*(embed x).1,t*(embed x).2)
  invariant : ∀ x, norm (unit x) = norm x

theorem orbit_action (C : NormOrbit) (x : ZVec) (k : ℕ) :
    C.embed (C.unit^[k] x) = (C.a^k*(C.embed x).1,C.t^k*(C.embed x).2) ∧
    C.norm (C.unit^[k] x) = C.norm x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',C.action,ih.1,C.invariant,ih.2]
    simp [pow_succ']; constructor <;> ring

theorem lift_positive (C : NormOrbit) (x : ZVec) (hx : 0<C.norm x) :
    ∃ y, nonnegative y ∧ C.norm y=C.norm x := by
  have HH := eventually_in_orthant C.inv C.expands ((C.positive x).1 hx) C.contracts
    (v := (C.embed x).2) C.axis C.shift
  obtain ⟨k,hk⟩ := HH.exists
  have he := orbit_action C x k
  refine ⟨C.unit^[k] x,fun i => ?_,he.2⟩
  have H := hk i
  rw [← he.1,C.recover] at H
  exact_mod_cast (by linarith : (0:ℝ) ≤ ((C.unit^[k] x i : ℤ) : ℝ))

/-- A small box accounts for all nonpositive values. Any positive signed
lattice solution of the threshold lifts into the orthant at the same value. -/
theorem box_or_coset (C : NormOrbit) (bound : ℤ) (thresholdValue : ℤ)
    (small : ∀ x, nonnegative x → C.norm x ≤ 0 → ∀ i, x i ≤ bound) :
    (∃ x, nonnegative x ∧ C.norm x ≤ thresholdValue) ↔
    (∃ x, nonnegative x ∧ (∀ i, x i ≤ bound) ∧ C.norm x ≤ thresholdValue) ∨
      (∃ x, 0 < C.norm x ∧ C.norm x ≤ thresholdValue) := by
  constructor
  · rintro ⟨x,hx,h⟩
    by_cases hn : 0 < C.norm x
    · exact Or.inr ⟨x,hn,h⟩
    · exact Or.inl ⟨x,hx,small x hx (le_of_not_gt hn),h⟩
  · rintro (⟨x,hx,_,h⟩ | ⟨x,hp,h⟩)
    · exact ⟨x,hx,h⟩
    · obtain ⟨y,hy,eq⟩ := lift_positive C x hp
      exact ⟨y,hy,eq.trans_le h⟩

theorem small_box {s s₀ μ : ℝ} (x : ZVec) (hx : nonnegative x) (hm : 0 < μ)
    (h : s₀ + μ*(∑ i, (x i : ℝ)) ≤ s) (hn : s ≤ 0) (i : Fin 3) :
    (x i : ℝ) ≤ -s₀ / μ := by
  have hxi : (x i : ℝ) ≤ ∑ j, (x j : ℝ) :=
    Finset.single_le_sum (f := fun j => (x j : ℝ)) (fun j _ => by change (0 : ℝ) ≤ (x j : ℝ); exact_mod_cast hx j) (Finset.mem_univ i)
  rw [le_div_iff₀ hm]
  nlinarith only [mul_le_mul_of_nonneg_left hxi hm.le,h,hn]

end CubicThresholdGeometry

