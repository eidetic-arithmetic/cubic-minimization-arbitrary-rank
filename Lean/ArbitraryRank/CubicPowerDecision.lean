import CubicPowerSearch
import CubicLogReal
import CubicRealTable

/-! The exponent problems in the real sieve are simultaneous
strict signs with one coefficient per real slot. Zero coefficients
and identically zero rows are allowed in this input. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
open Galois
variable {ι β κ : Type} [Fintype β] {f : Marked ι} {c : Cover f β}
  [Fintype κ] {B : κ → β → ℝ*}

def rawSystem (hB : ∀ j k, Alg (B j k)) : PowerSystem β where
  J := κ
  row j := {
    I := β
    a := B j
    l := coord
    alg := hB j
    int := fun k i => unitV_zed i k }
  strict _ := true

variable (a : c.UnitBasis)

theorem query_iff (hB : ∀ j k, Alg (B j k)) :
    SignQuery a.bases B ↔ (rawSystem hB).Feasible (SignDomain.start (realOp a.M)) := by
  have he (z : β → ℤ) : ∀ k, exponential (realOp a.M (zvec z) k) =
      ∏ i, a.bases k i ^ z i := by
    have hx : zvec z = realVec (fun i => (z i : ℝ)) :=
      funext fun i => (map_intCast realH (z i)).symm
    intro k
    rw [hx,realOp_apply,← a.multiplier_apply]
    rfl
  have hp (z : β → ℤ) : (rawSystem hB).Pass (realOp a.M (zvec z)) ↔
      ∀ j, 0 < ∑ k, B j k * ∏ i, a.bases k i ^ z i := by
    simp only [PowerSystem.Pass,rawSystem,PowerRow.eval,PowerRow.term,ite_true,coord_apply,he]
    rfl
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,Submodule.mem_top,zvec_zed z,(hp z).mpr hz⟩
  · rintro ⟨x,_,hz,hh⟩
    obtain ⟨z,rfl⟩ := hz.exact
    exact ⟨z,(hp z).mp hh⟩

variable [DecidableEq β]
def powerDecision (R : Elimination) (h : LogEnvelope (realOp a.M))
    (hl : LogEntries (realOp a.M)) (U : UnitBounds) (S : RealLogIndependence) :
    PowerDecision a.bases where
  run B hB := @decide _ (PowerSystem.decideAt R h hl U S (rawSystem hB))
  spec B hB := by
    let _ := PowerSystem.decideAt R h hl U S (rawSystem hB)
    exact decide_eq_true_iff.trans (query_iff a hB).symm

#print axioms powerDecision
end CubicMin.RCF
