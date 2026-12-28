import Squares.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
A vector polynomial of degree at most n, presented without a choice of basis.
We need only degree upper bounds and scalar comparisons on both integer tails.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

inductive PolySeq {V : Type} [AddCommGroup V] [Module ℚ V] : ℕ → (ℤ → V) → Prop where
  | const {n : ℕ} (v : V) : PolySeq n (fun _ => v)
  | add {n : ℕ} {f g : ℤ → V} (hf : PolySeq n f) (hg : PolySeq n g) :
      PolySeq n (fun x => f x + g x)
  | mulX {n : ℕ} {f : ℤ → V} (hf : PolySeq n f) :
      PolySeq (n+1) (fun x => (x : ℚ) • f x)

namespace PolySeq
variable {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U] {m n : ℕ} {f : ℤ → V} {g : ℤ → W}

theorem mono (h : PolySeq m f) (hm : m ≤ n) : PolySeq n f := by
  induction h generalizing n with
  | const => exact const _
  | add _ _ ia ib => exact (ia hm).add (ib hm)
  | mulX _ ih =>
    cases n with
    | zero => omega
    | succ => exact (ih (by omega)).mulX

theorem linear (h : PolySeq m f) (A : V →ₗ[ℚ] W) : PolySeq m (fun x => A (f x)) := by
  induction h with
  | const => exact const _
  | add _ _ ia ib => simp only [map_add]; exact ia.add ib
  | mulX _ ih => simp only [map_smul]; exact ih.mulX

theorem pair (hf : PolySeq m f) (hg : PolySeq n g) (A : V →ₗ[ℚ] W →ₗ[ℚ] U) :
    PolySeq (m+n) (fun x => A (f x) (g x)) := by
  induction hf with
  | const v => exact (hg.linear (A v)).mono (by omega)
  | add _ _ ia ib =>
    simp only [map_add,LinearMap.add_apply]
    exact ia.add ib
  | @mulX d _ _ ih =>
    simp only [map_smul,LinearMap.smul_apply]
    rw [show d+1+n = d+n+1 by omega]
    exact ih.mulX

theorem sub (h : PolySeq n f) {g : ℤ → V} (k : PolySeq n g) :
    PolySeq n (fun x => f x - g x) := by
  simpa only [LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg] using
    h.add (k.linear (-LinearMap.id : V →ₗ[ℚ] V))

theorem scale (h : PolySeq n f) (a : ℚ) : PolySeq n (fun x => a • f x) :=
  h.linear (a • LinearMap.id)

theorem affine (a b : V) : PolySeq 1 (fun x : ℤ => a + (x : ℚ) • b) :=
  (const a).add (const b).mulX

theorem quadratic (a b c : V) :
    PolySeq 2 (fun x : ℤ => a + (x : ℚ) • (b + (x : ℚ) • c)) :=
  (const a).add (affine b c).mulX

theorem large (K : ℚ) : ∀ᶠ x : ℤ in cofinite, K < |(x : ℚ)| := by
  let n := ⌈K⌉ + 1
  have hn : K < (n : ℚ) := by
    simp only [n,Int.cast_add,Int.cast_one]
    exact (Int.le_ceil K).trans_lt (lt_add_one _)
  apply eventually_cofinite.mpr
  apply (finite_Icc (-n) n).subset
  intro x hx
  have h : |(x : ℚ)| ≤ K := le_of_not_gt hx
  have a := abs_le.mp (h.trans hn.le)
  exact ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩

theorem estimate {f : ℤ → ℚ} (h : PolySeq n f) :
    ∃ B : ℚ, 0 < B ∧ ∀ᶠ x in cofinite, |f x| ≤ B * |(x : ℚ)|^n := by
  induction h with
  | @const d c =>
    refine ⟨|c|+1,by positivity,?_⟩
    filter_upwards [large 1] with x hx
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx.le))
  | @add d f g _ _ ia ib =>
    obtain ⟨B,hB,hf⟩ := ia
    obtain ⟨D,hD,hg⟩ := ib
    refine ⟨B+D,by positivity,?_⟩
    filter_upwards [hf,hg] with x ha hb
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | @mulX d f _ ih =>
    obtain ⟨B,hB,hf⟩ := ih
    refine ⟨B,hB,?_⟩
    filter_upwards [hf] with x ha
    rw [smul_eq_mul,abs_mul,pow_succ,← mul_assoc,mul_comm |(x : ℚ)|]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- Any degree strictly below d loses to every positive multiple of |x|^d. -/
theorem dominated {f : ℤ → ℚ} (h : PolySeq n f) (lt : n < m) {ε : ℚ} (he : 0 < ε) :
    ∀ᶠ x in cofinite, |f x| < ε * |(x : ℚ)|^m := by
  obtain ⟨B,_,hb⟩ := h.estimate
  filter_upwards [hb,large (B / ε),large 1] with x hx hl ho
  have h' : B < ε * |(x : ℚ)| := (div_lt_iff₀' he).mp hl
  have ax : 0 < |(x : ℚ)| := zero_lt_one.trans ho
  apply lt_of_le_of_lt hx
  calc
    _ < (ε * |(x : ℚ)|) * |(x : ℚ)|^n := mul_lt_mul_of_pos_right h' (by positivity)
    _ = ε * |(x : ℚ)|^(n+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ho.le lt) he.le

end PolySeq
end Squares.One
