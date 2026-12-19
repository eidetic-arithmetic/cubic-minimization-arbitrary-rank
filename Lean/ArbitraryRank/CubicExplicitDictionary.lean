import CubicExplicitIteration
import CubicProofWeight
import CubicLowerEstimate

/-! A single finite dictionary contains both the coefficients and all character values on the coordinate vectors. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)
variable {m H : ℕ} {M : Op (Fin m)} {R : PowerRow (Fin m)}
  {E : IntermediateField ℚ Galois.K} [NumberField E]


def dictionary (M : Op (Fin m)) (R : PowerRow (Fin m)) (i : R.I) : Option (Fin m) → ℝ*
  | none => R.a i
  | some j => weights M (R.l i) j

theorem dict_alg (hl : LogEntries M) (R : PowerRow (Fin m)) :
    ∀ i j, Alg (dictionary M R i j)
  | i, none => R.alg i
  | i, some j => weights_alg hl (R.int i) j

theorem dict_nz (M : Op (Fin m)) (ha : ∀ i, R.a i ≠ 0) :
    ∀ i j, dictionary M R i j ≠ 0
  | i, none => ha i
  | i, some j => (weights_pos M (R.l i) j).ne'

structure Matched (E : IntermediateField ℚ Galois.K) [NumberField E]
    (M : Op (Fin m)) (R : PowerRow (Fin m)) (H : ℕ) where
  x : R.I → Option (Fin m) → E
  fits : ∀ i j, Galois.Rel (dictionary M R i j) (x i j).val
  cost : ∀ i j, logHeight₁ (x i j) ≤ H
  nz : ∀ i j, x i j ≠ 0

theorem matched {B D d : ℕ} {f : ℕ → ℤ} (hc : Certified B D d f)
    (hl : LogEntries M) (ha : ∀ i, R.a i ≠ 0)
    (he : ∀ i j, Equation D d f (dictionary M R i j)) :
    Nonempty (Matched (ambient d f) M R (cap B)) := by
  choose x hx hh using fun i j => hc.realize (dict_alg hl R i j) (he i j)
  refine ⟨x,hx,hh,fun i j h => dict_nz M ha i j ((hx i j).zero_iff.mpr ?_)⟩
  rw [h]; rfl

def reading (E : IntermediateField ℚ Galois.K) :=
  InfinitePlace.mk (Galois.embed.comp E.val).toRingHom

omit [NumberField E] in
theorem read_abs {y : ℝ*} {z : E} (h : Galois.Rel y z.val) : coeRingHom (reading E z) = |y| := by
  obtain ⟨u,rfl,hu⟩ := h
  change coeRingHom ‖Galois.embed z.val‖ = |coeRingHom u|
  rw [← hu,← map_abs]
  change coeRingHom ‖(u:ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs]

omit [NumberField E] in
theorem read_zero {y : ℝ*} {z : E} (h : Galois.Rel y z.val) : y = 0 ↔ z = 0 :=
  h.zero_iff.trans ⟨fun e => Subtype.ext e,fun e => by rw [e];rfl⟩

namespace Matched
variable (t : Matched E M R H)

def term (z : Fin m → ℤ) (i : R.I) :=
  t.x i none * word (fun j => t.x i (some j)) z

theorem term_nz (z) (i) : t.term z i ≠ 0 :=
  mul_ne_zero (t.nz i none) (word_ne (v := fun j => t.x i (some j)) (fun j => t.nz i (some j)) z)

theorem term_rel (z) (i) :
    Galois.Rel (R.term (M (zvec z)) i) (t.term z i).val := by
  have h (j : Fin m) : Galois.Rel (weights M (R.l i) j) (E.val (t.x i (some j))) := t.fits i (some j)
  have he := word_rel h z
  rw [weights_word] at he
  change Galois.Rel _ (E.val (t.term z i))
  rw [term,map_mul]
  simp only [word,map_prod,map_zpow₀]
  exact (t.fits i none).mul he

theorem sum_rel (z) (s : Finset R.I) :
    Galois.Rel (∑ i ∈ s, R.term (M (zvec z)) i) (∑ i ∈ s, t.term z i : E).val := by
  change Galois.Rel _ (E.val _)
  rw [map_sum]
  exact Galois.Corresponds.sum fun i _ => t.term_rel z i

theorem regular (z) : R.Regular (M (zvec z)) ↔ Live (t.term z) := by
  unfold PowerRow.Regular Live
  exact forall_congr' fun s => imp_congr_right fun _ => not_congr (read_zero (t.sum_rel z s))

end Matched

#print axioms matched
#print axioms Matched.regular
end CubicMin.Explicit
