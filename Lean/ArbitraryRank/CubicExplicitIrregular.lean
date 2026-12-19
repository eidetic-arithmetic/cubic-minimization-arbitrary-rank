import CubicExplicitBudget

/-! If any subsum vanishes, a character ratio occurs in the computed list. Both the coefficients and the exponent differences are accounted for. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation Machine.Powers UnitEstimate Hyperreal
open Fintype (card)
variable {m H : ℕ} {M : Op (Fin m)} {R : PowerRow (Fin m)}
  {E : IntermediateField ℚ Galois.K} [NumberField E]


theorem rel_div {x y : ℝ*} {a b : Galois.K} (ha : Galois.Rel x a) (hb : Galois.Rel y b) :
    Galois.Rel (x / y) (a / b) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  exact ⟨u/v,map_div₀ ..,by rw [map_div₀,hu,hv,map_div₀]⟩

namespace Matched
variable (t : Matched E M R H)

theorem exceptional (A : EffectiveSubspace.Statement) (h : Data E H) (b : ℕ)
    {z : Fin m → ℤ} (hl : ¬Live (t.term z)) :
    pair (t.term z) (ratios (card R.I) (budget H (card R.I) m b)) := by
  unfold Live at hl
  push Not at hl
  obtain ⟨s,hs,he⟩ := hl
  have : Nonempty s := hs.to_subtype
  obtain ⟨T,hp,hu⟩ := t.prices b
  have hc : card s ≤ card R.I := (Fintype.card_coe s).trans_le (Finset.card_le_univ _)
  apply pair.comp (f := fun j : s => j.val) _ Subtype.val_injective
  apply zero_law A E (card R.I) (h.mono pay) hc
    (hc.trans ((Nat.le_succ _).trans pay_card)) hp _
    (fun j => t.term_nz z j.val) (fun j => hu z j.val)
  exact (Finset.sum_coe_sort s _).trans he

def quotient (z) (i j) := (t.term z i / t.term z j) * t.x j none * (t.x i none)⁻¹

theorem quotient_cost {z i j c} (hc : logHeight₁ (t.term z i / t.term z j) ≤ (c:ℕ)) :
    logHeight₁ (t.quotient z i j) ≤ ((c+H+H:ℕ):ℝ) := by
  rw [quotient,Nat.cast_add,Nat.cast_add]
  apply (logHeight₁_mul_le ..).trans
  rw [logHeight₁_inv]
  exact add_le_add ((logHeight₁_mul_le ..).trans (add_le_add hc (t.cost _ _))) (t.cost _ _)

theorem quotient_rel (ha : ∀ i, R.a i ≠ 0) (z i j) :
    Galois.Rel (termRatio R i j (M (zvec z))) (t.quotient z i j).val := by
  have he : termRatio R i j (M (zvec z)) =
      R.term (M (zvec z)) i / R.term (M (zvec z)) j * R.a j / R.a i := by
    rw [termRatio,LinearMap.sub_apply,exponential_sub,PowerRow.term,PowerRow.term]
    have hi := ha i
    have hj := ha j
    have hn := (exponential_pos (R.l j (M (zvec z)))).ne'
    field_simp
  change Galois.Rel _ (E.val (t.quotient z i j))
  rw [he,quotient,← div_eq_mul_inv,map_div₀,map_mul,map_div₀]
  exact rel_div ((rel_div (t.term_rel z i) (t.term_rel z j)).mul (t.fits j none)) (t.fits i none)

include t in
theorem irregular (A : EffectiveSubspace.Statement) (h : Data E H) (ha : ∀ i, R.a i ≠ 0)
    {b v : ℕ} {D : Dialect} (hv : FullList D H (exceptions H (card R.I) m b) v)
    (x : Space (Fin m)) (hx : ZedV x) (hl : ¬R.Regular (M x)) :
    ∃ i j : R.I, i ≠ j ∧ ∃ k, termRatio R i j (M x) = values D v k := by
  obtain ⟨z,rfl⟩ := hx.exact
  obtain ⟨i,j,hij,hr⟩ := t.exceptional A h b (fun e => hl ((t.regular z).mpr e))
  exact ⟨i,j,hij,hv.has h.deg (t.quotient_rel ha z i j) (t.quotient_cost hr)⟩

end Matched

#print axioms Matched.irregular
end CubicMin.Explicit
