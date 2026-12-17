import CubicSurfaceChart
import CubicSurfaceHessian
import CubicFourCharts

/-! Orthant input, the lattice in the sheared coordinates, and full objective transport. -/
namespace CubicSurfaceOrthant
open CubicPolyhedra CubicSingularJoins CubicGaloisDescent CubicRationalEnvelope
open CubicSurfaceChart CubicSurfaceField CubicSurfaceClassification NumberField
open CubicOrthantReduction IntegerMonoidCover

noncomputable def normalized (d : V ℝ) (i : Fin 4) := (d 0)⁻¹*d i

def rationalPlane (f : Objective 4) := ∃ S : Submodule ℂ (V ℂ), Module.finrank ℂ S=2 ∧
    Submodule.span ℂ (rationalPoints S)=S ∧ ∀ x,singular f x ↔ x∈S

structure Presentation (f : Objective 4) (d : V ℝ) where
  field : NumberField (coordField d)
  degree : Module.finrank ℚ (coordField d)=3
  realPlaces : @InfinitePlace.nrRealPlaces (coordField d) _ field = 1
  normal : Point 4
  transverse : V ℚ
  scale : ℚ
  coordinates : (coordField d × ℚ) ≃ₗ[ℚ] V ℚ
  nonzeroNormal : normal≠0
  nonzeroScale : scale≠0
  nodes : ∀ φ : coordField d →+* ℂ, singular f (φ ∘ coord d) ∧
    (CubicSurfaceHessian.hessian f 0 (φ ∘ coord d)).det ≠ 0
  transversePositive : 0 < polar f castQ ((algebraMap ℚ ℝ) ∘ transverse) d
  traceCoordinates : ∀ z t,coordinates (z,t)=traceMap d z+t • transverse
  normalCoordinate : ∀ z t,equation normal (coordinates (z,t))=t
  leadingIdentity : ∀ z t,cubic f castQ (coordinates (z,t)) = scale*Algebra.norm ℚ z +
    t^2*polar f castQ transverse (traceMap d z) + t^3*cubic f castQ transverse

private theorem real_form (f : Objective 4) (x : V ℝ) : cubic f castQ x=TernaryLeading.form f x := by
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change (p.1:ℝ)*atom x x x p.2+cubic ps castQ x=(p.1:ℝ)*TernaryLeading.monH p.2 x+_
    rw [ih]; cases e : p.2 <;> rfl

theorem from_orthant (f : Objective 4) (d : V ℝ) (interior : ∀ i,0<d i)
    (irrational : ¬∀ i,∃ q : ℚ,(q:ℝ)=normalized d i) (hz : TernaryLeading.form f d=0)
    (cop : CubicSecondOrder.copositive f) (irr : Irreducible (leading f : Poly 4 ℂ)) :
    rationalPlane f ∨ Nonempty (Presentation f (normalized d)) := by
  have one : normalized d 0=1 := inv_mul_cancel₀ (interior 0).ne'
  have zero : cubic f castQ (normalized d)=0 := by
    rw [real_form]; change TernaryLeading.form f (fun i => _*d i)=0
    rw [TernaryLeading.form_scale,hz,mul_zero]
  have pos : ∀ᶠ x in nhds (normalized d),0≤cubic f castQ x := by
    have near : ∀ᶠ x in nhds (normalized d),∀ i,0<x i := by
      apply Filter.eventually_all.mpr
      intro i
      exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds
        (show 0<normalized d i from mul_pos (inv_pos.mpr (interior 0)) (interior i)))
    filter_upwards [near] with x hx
    rw [real_form]; exact cop x (fun i => (hx i).le)
  rcases surface f 0 _ one irrational zero pos irr with plane|⟨nf,deg,r,ordinary,ind,sg,_⟩
  · exact Or.inl plane
  · letI := nf
    obtain ⟨a,v,k,E,an,kn,env,rep,outer,ident⟩ := norm_chart f _ deg irr ind sg
    have av := outer 0 1
    rw [rep,map_zero,one_smul,zero_add] at av
    exact Or.inr ⟨⟨nf,deg,r,a,v,k,E,an,kn,fun φ => ⟨sg φ, CubicSurfaceHessian.conjugate_nodes f 0 _ one ordinary φ⟩,
      positive_coupling f _ a v env av ordinary,rep,outer,ident⟩⟩

/-- The trace coefficient is nonzero, and its pairing takes the explicit value
three at its inverse. -/
theorem coupling_witness {f : Objective 4} {d : V ℝ} (P : Presentation f d) :
    let β := polar f castQ ((algebraMap ℚ (coordField d)) ∘ P.transverse) (coord d)
    0 < (β:ℝ) ∧ polar f castQ P.transverse (traceMap d β⁻¹)=3 := by
  letI := P.field
  let β := polar f castQ ((algebraMap ℚ (coordField d)) ∘ P.transverse) (coord d)
  have e : (β:ℝ)=polar f castQ ((algebraMap ℚ ℝ) ∘ P.transverse) d := by
    exact polar_cast (algebraMap (coordField d) ℝ) f _ _
  have pos : 0<(β:ℝ) := e ▸ P.transversePositive
  have nz : β≠0 := fun h => pos.ne' (by simp [h])
  refine ⟨pos,?_⟩
  rw [trace_coupling]
  change Algebra.trace ℚ (coordField d) (β⁻¹*β)=3
  rw [inv_mul_cancel₀ nz]
  have one := Algebra.trace_algebraMap (S:=coordField d) (1:ℚ)
  simpa [P.degree] using one

attribute [local irreducible] CubicBoundedRadical.four CubicConeRanks.ConeClass CubicFourCharts.atFour

/-- The existing radical/cone algorithm supplies its certified answer on its own branch.
The required residual input is a geometric description of a zero, before constructing
any number field, lattice, or norm chart. -/
theorem prepare (f : Objective 4)
    (residual : CubicBoundedRadical.four f=none → ¬CubicConeRanks.ConeClass 4 f →
      ∃ d : V ℝ, (∀ i,0<d i) ∧ (¬∀ i,∃ q : ℚ,(q:ℝ)=normalized d i) ∧
        TernaryLeading.form f d=0 ∧ CubicSecondOrder.copositive f ∧ Irreducible (leading f : Poly 4 ℂ)) :
    (∃ p : CubicBoundedRadical.four f=none → CubicConeRanks.ConeClass 4 f,
      IntegerLineOptimizer.Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (CubicFourCharts.atFour f p)) ∨
      rationalPlane f ∨ ∃ d : V ℝ, Nonempty (Presentation f (normalized d)) := by
  classical
  by_cases h : CubicBoundedRadical.four f=none → CubicConeRanks.ConeClass 4 f
  · exact Or.inl ⟨h,CubicFourCharts.at_four f h⟩
  push_neg at h
  obtain ⟨d,hi,irr,zero,cop,absirr⟩ := residual h.1 h.2
  exact Or.inr ((from_orthant f d hi irr zero cop absirr).imp_right (fun hp => ⟨d,hp⟩))

/-- Keep the constant, linear and quadratic input terms in their sparse representation. -/
def lower {n : ℕ} (f : Objective n) : Objective n := f.filter fun p => match p.2 with
  | .cubic _ _ _ => false
  | _ => true

theorem lower_identity {n : ℕ} (f : Objective n) (x : Point n) :
    evaluate f x=cubic f castQ (rational x)+evaluate (lower f) x := by
  induction f with
  | nil => simp [evaluate,cubic,tri,lower]
  | cons p ps ih =>
    obtain ⟨c,m⟩ := p
    cases m <;> simp only [evaluate,lower,List.filter_cons,List.map_cons,List.sum_cons,
      Bool.false_eq_true,if_false,if_true,Prod.mk.injEq] at ih ⊢ <;>
      simp [cubic,tri,atom,castQ,Monomial.eval,rational] at ih ⊢ <;> linear_combination ih

variable {F : Type*} [Field F] [CharZero F]
noncomputable def generator (E : (F × ℚ) ≃ₗ[ℚ] V ℚ) (i : Fin 4) :=
  E.symm ((Pi.basisFun ℚ (Fin 4)) i)

theorem lattice_sum (E : (F × ℚ) ≃ₗ[ℚ] V ℚ) (x : Point 4) :
    ∑ i,(x i:ℚ) • generator E i=E.symm (rational x) := by
  have h := congrArg E.symm ((Pi.basisFun ℚ (Fin 4)).sum_repr (rational x))
  simpa only [generator,map_sum,map_smul,Pi.basisFun_repr,rational] using h

/-- In translated chart coordinates the nonnegative lattice is the intersection of
four explicit inequalities with the coset of the four displayed generators. -/
theorem cone_coset (E : (F × ℚ) ≃ₗ[ℚ] V ℚ) (o y : F × ℚ) :
    (∃ z : Fin 4 → ℕ,y=o+E.symm (rational (intPoint z))) ↔
      (∀ i,0≤E (y-o) i) ∧ ∃ m : Point 4, y=o+∑ i,(m i:ℚ) • generator E i := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨?_,intPoint z,by rw [lattice_sum]⟩
    intro i; simp [rational,intPoint]
  · rintro ⟨h,m,hm⟩
    rw [lattice_sum] at hm
    have em : E (y-o)=rational m := by simp [hm]
    have nn (i : Fin 4) : (0 : ℤ) ≤ m i := by
      have H := h i; rw [em] at H; change (0:ℚ) ≤ (m i:ℚ) at H; exact_mod_cast H
    refine ⟨fun i => (m i).toNat,?_⟩
    have eq : intPoint (fun i => (m i).toNat)=m :=
      funext (fun i => Int.toNat_of_nonneg (nn i))
    rwa [eq]

/-- The identity includes all lower-degree coefficients and evaluates at the original
integer point. For a monoid cell its polynomial pullback already includes the anchor. -/
theorem full_objective {f : Objective 4} {d : V ℝ} (P : Presentation f d) (x : Point 4) :
    let u := P.coordinates.symm (rational x)
    evaluate f x = P.scale*Algebra.norm ℚ u.1 +
      u.2^2*polar f castQ P.transverse (traceMap d u.1) +
      u.2^3*cubic f castQ P.transverse + evaluate (lower f) x := by
  let u := P.coordinates.symm (rational x)
  have h := P.leadingIdentity u.1 u.2
  rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at h
  rw [lower_identity,h]

theorem cell_objective {n : ℕ} (c : Cell n) (four : c.rays.length=4) (f : Objective n)
    {d : V ℝ} (P : Presentation (four ▸ pullback c f) d) (z : Fin 4 → ℕ) :
    let u := P.coordinates.symm (rational (intPoint z))
    evaluate f (param c.anchor c.rays (fun i => z (Fin.cast four i))) =
      P.scale*Algebra.norm ℚ u.1 + u.2^2*polar (four ▸ pullback c f) castQ P.transverse (traceMap d u.1) +
      u.2^3*cubic (four ▸ pullback c f) castQ P.transverse + evaluate (lower (four ▸ pullback c f)) (intPoint z) := by
  have transport {k : ℕ} (h : k=4) (g : Objective k) :
      evaluate g (intPoint (fun i => z (Fin.cast h i)))=evaluate (h ▸ g) (intPoint z) := by subst k; rfl
  rw [←pullback_eval,transport four]
  exact full_objective P (intPoint z)

end CubicSurfaceOrthant

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceOrthant.from_orthant,
    `CubicSurfaceOrthant.coupling_witness,
    `CubicSurfaceOrthant.prepare,
    `CubicSurfaceOrthant.lower_identity,
    `CubicSurfaceOrthant.lattice_sum,
    `CubicSurfaceOrthant.cone_coset,
    `CubicSurfaceOrthant.full_objective,
    `CubicSurfaceOrthant.cell_objective]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
