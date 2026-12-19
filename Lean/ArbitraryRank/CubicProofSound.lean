import CubicProofTransfer
import CubicProofStep

/-! Soundness of the finite sign certificates. No hypothesis on logarithmic independence or the logarithmic envelope is needed for this direction. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical
open PowerSystem


variable {D : Dialect} {P : Book} {m v u s b t c a : ℕ} {M : Op (Fin m)}
  {U : EffectiveUnits D}

theorem diff_int {ι : Type} [Fintype ι] (R : PowerRow ι) (i k : R.I) :
    IntL (R.l i - R.l k) := fun j => (R.int i j).sub (R.int k j)

namespace EffectiveUnits

theorem Step.negative (h : U.Step M a P v u s b t c) (hd : Displays (array D m m a) M)
    (hl : LogEntries M) (hp : Sound D M P) : Negative M v (readSystem D m s) := by
  obtain ⟨hv,hc,hbc,ht,he,hr,hz⟩ := h
  let S := readSystem D m s
  let d := hv.domain hl
  have hclean : S.Clean d := neat.mp hc
  have he' (j : S.J) : Estimate D M (S.row j) b (U.limit m a (rowAt s j) b)
      (U.ratios m a (rowAt s j) b) := U.spec m a _ b M hd (hclean.coeff j)
  intro y hy hyv hyh
  obtain ⟨x,hx,hz',hs,hm⟩ := least hclean ⟨y,hyv,hy,hyh⟩
  by_cases ho : Box c x
  · exact he x hz' ho hx hs
  by_cases hg : S.Regular (M x)
  · obtain ⟨w,hw,hb,hw',hgap⟩ := Directions.use (d := d) ht hd hl.std hx hz' hm
      (fun h => ho (inside hbc h))
    have hpass := main hclean hs hg hgap (fun j =>
      (he' j).lower x hz' (fun h => ho (inside (hr j).1 h)) (hg j))
    exact (hz (hclean.strict hs hg) w hw hb hw'.mem hw'.out).reject hp hl hz' hx (d.move hx)
      (((S.leading w).polynomial_exp _).mpr hpass)
  obtain ⟨j,hj⟩ := not_forall.mp hg
  obtain ⟨i,k,hik,e,ha⟩ := (he' j).ratios x hz' hj
  have ha' : 0 < values D (U.ratios m a (rowAt s j) b) e := ha ▸ exponential_pos _
  exact ((hr j).2 i k hik e ha').reject hp hl (diff_int (S.row j) i k) (D.alg _) ha' hz' hx ha hs

theorem verified_sound (h : Verified (U.rule M a) P)
    (hd : Displays (array D m m a) M) (hl : LogEntries M) : Sound D M P :=
  by_induction (fun _ _ hs hr => Step.negative hr hd hl hs) h

end EffectiveUnits

#print axioms EffectiveUnits.Step.negative
#print axioms EffectiveUnits.verified_sound
end CubicMin.Machine.Powers
