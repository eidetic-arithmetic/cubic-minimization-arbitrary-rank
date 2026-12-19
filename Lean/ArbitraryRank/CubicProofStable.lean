import CubicProofGrid
import CubicProofTests

/-! Certifying the preservation of a rational subspace by the logarithm matrix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {A : Context} {D : Dialect} {v c : A → ℕ}

theorem Data.stable (q : Data D A) (hv : Knows A v) (hc : Knows A c) :
    Says D A (fun p => Stable (q.M p) (v p) (c p)) := by
  have hw : Vector D q.axes (fun p => weights (q.M p) 0) := by
    intro B j i _
    exact Expr.one.congr fun p => by simp [weights,exponential_zero]
  refine Says.both (certProgram hv hw Expr.one hc) ?_
  refine Says.allZ q.axes hc ?_
  intro B j x hx hz hb
  exact (memberProgram (j.known hv) hx).imp
    ((q.pull j).image (j.known hv) hx (j.known hc) hz hb)

variable {m v u c : ℕ} {M : Op (Fin m)}

def Valid (M : Op (Fin m)) (v u c : ℕ) :=
  Stable M v c ∧ Stable M u c ∧ plane m u ≤ plane m v

def Valid.domain (h : Valid M v u c) (hm : LogEntries M) : SignDomain M where
  V := plane m v
  U := plane m u
  incl := h.2.2
  big := rational _ _
  small := rational _ _
  move := h.1.invariant hm
  ignore := h.2.1.invariant hm

theorem valid_eventually (hm : LogEntries M) (d : SignDomain M)
    (hv : plane m v = d.V) (hu : plane m u = d.U) :
    ∃ b, ∀ c ≥ b, Valid M v u c := by
  obtain ⟨r,hr⟩ := stable_eventually hm (v := v) (hv.symm ▸ d.move)
  obtain ⟨s,hs⟩ := stable_eventually hm (v := u) (hu.symm ▸ d.ignore)
  refine ⟨r+s,fun c hc => ⟨hr _ (by omega),hs _ (by omega),?_⟩⟩
  rw [hv,hu]
  exact d.incl

theorem Data.valid (q : Data D A) {v u c : A → ℕ} (hv : Knows A v)
    (hu : Knows A u) (hc : Knows A c) : Says D A (fun p => Valid (q.M p) (v p) (u p) (c p)) :=
  (q.stable hv hc).both ((q.stable hu hc).both (leProgram q.hm hu hv))

#print axioms Data.stable
#print axioms valid_eventually
#print axioms Data.valid
end CubicMin.Machine.Powers
