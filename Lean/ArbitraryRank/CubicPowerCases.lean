import CubicPowerCut
import CubicUnitBounds

/-! Exhaustion by a bounded box, a finite list of translates, and
a finite list of leading systems. The latter two families have
strictly smaller rank in the quotient of the exponent space. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
open RCF
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {s : PowerSystem ι} (B : Bounds d s)

def Bounds.Bounded : Prop :=
  ∃ x, ZedV x ∧ Box B.c x ∧ x ∈ d.V ∧ s.Pass (M x)

def Bounds.Cancel (hc : s.Clean d) : Prop :=
  ∃ j, ∃ p : (s.row j).Pair, ∃ a : B.E j, (hc.cut j p).Hit a.val s

def Bounds.Rays (h : LogEnvelope M) : Prop :=
  s.Strict ∧ ∃ e : ι → RCF.Small B.b, ∃ hv : d.Direction (point e),
    (s.leading (point e)).Projected (d.enlarge h hv)

theorem Bounds.cases_iff (h : LogEnvelope M) (S : RealLogIndependence)
    (hl : LogEntries M) (hc : s.Clean d) :
    s.Feasible d ↔ B.Bounded ∨ B.Cancel hc ∨ B.Rays h := by
  constructor
  · intro hs
    obtain ⟨x,hx,hz,hp,hm⟩ := least hc hs
    by_cases ho : Box B.c x
    · exact Or.inl ⟨_,hz,ho,hx,hp⟩
    right
    by_cases hr : s.Regular (M x)
    · obtain ⟨v,hv,hb,hd,hg⟩ := B.covers x hx hz hm fun hb => ho (inside B.limit hb)
      obtain ⟨e,rfl⟩ := point_of hv hb
      exact Or.inr ⟨hc.strict hp hr,e,hd,project ⟨_,hx,hz,main hc hp hr hg (B.lower x hz ho hr)⟩⟩
    · obtain ⟨j,hj⟩ := not_forall.mp hr
      obtain ⟨i,k,hne,he⟩ := B.ratios j x hz hj
      exact Or.inl ⟨j,⟨(i,k),hne⟩,⟨_,he⟩,Cut.hit _ _ hx hz hp rfl⟩
  · rintro (⟨x,hz,_,hx,hp⟩ | ⟨j,p,a,x,hx,hz,hp,-⟩ | ⟨hs,e,hv,hp⟩)
    · exact ⟨_,hx,hz,hp⟩
    · exact ⟨_,hx,hz,hp⟩
    · exact lift_projected h S hl hc hs hv hp

def Bounds.test [DecidableEq ι] (hl : LogEntries M) :
    Check fun _ : Space Empty => B.Bounded := by
  refine Check.somePoint B.c (fun _ x => x ∈ d.V ∧ s.Pass (M x)) ?_
  intro e
  let x := Tuple.lit (Γ := Empty) (point_zed e).rat.alg
  let y := Tuple.lit (Γ := Empty) (hl.alg (point_zed e))
  exact (x.member d.big).both ((y.polynomial s).congr fun _ _ => s.polynomial_exp _)

#print axioms Bounds.cases_iff
#print axioms Bounds.test
end CubicMin.PowerSystem
