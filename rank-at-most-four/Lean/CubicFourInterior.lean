import CubicTwoControlCones

namespace CubicFourInterior
open CubicPolyhedra CubicSingularJoins CubicSurfaceNodes CubicSurfaceLocus
open CubicCriticalTail CubicSecondOrder IntegerLineOptimizer TernarySlices
open CubicFiberReduction TernaryLeading CubicBoundaryEscape

attribute [local irreducible] RankThreeMinimum.solve RankThreeMinimum.localSolve onUnion CubicBoundaryGrid.atGrid

/-- The statement is geometric. All the optimizer reads at runtime is the sparse objective. -/
def Interior (f : Objective 4) := Irreducible (leading f : Poly 4 ℂ) ∧
  ∃ d : Vec 4 ℝ,∃ j : Fin 4,d j=1 ∧ (∀ i,0<d i) ∧ cubic f castQ d=0 ∧
    ∀ᶠ x in nhds d,0≤cubic f castQ x

private theorem fac (f : Objective 4) : Correct (evaluate f)
    (Covered (faces (fun _ : Fin 4 => (1:ℤ)))) (boundary f) := by
  unfold boundary
  exact onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
    (faces (fun _ : Fin 4 => (1:ℤ))) (faces_drop _)

private theorem same (f : Objective 4) (x : Vec 4 ℝ) : form f x=cubic f castQ x := by
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change (p.1:ℝ)*monH p.2 x+form ps x=(p.1:ℝ)*atom x x x p.2+cubic ps castQ x
    rw [ih]; cases p.2 <;> rfl

theorem boundary_cop (f : Objective 4) (h : Interior f) (finite : boundary f≠.unbounded) :
    copositive f := by
  obtain ⟨_,d,_,_,pos,zero,near⟩ := h
  obtain ⟨S,ds,sg,_⟩ := real_locus f zero near
  by_contra! neg
  have bad : ¬∀ v : Vec 4 ℝ,(∀ i,0≤v i) → 0≤cubic f castQ v := by
    intro hc; apply neg; intro v hv; rw [same]; exact hc v hv
  obtain ⟨u,ub,hu⟩ := boundary_negative f d pos ((sg d).mp ds)
    (fun v _ => (transverse f zero near v).1) bad
  have escape := facet_escape f ub hu
  have H := fac f
  cases e : boundary f with
  | empty => rw [e] at H; obtain ⟨x,hx,_⟩ := escape 0; exact H x hx
  | minimum y => rw [e] at H; obtain ⟨x,hx,lt⟩ := escape (evaluate f y); exact (not_lt_of_ge (H.2 x hx)) lt
  | unbounded => exact finite e

abbrev Witness := Sum (CubicCriticalTail.Certificate 3) CubicIntervalCertificate.Data
def check (f : Objective 4) : Witness → Bool
  | .inl z => decide (CubicCriticalTail.passes f z)
  | .inr z => CubicIntervalCertificate.test f z
def act (f : Objective 4) : Witness → Answer (Point 4)
  | .inl z => CubicCriticalTail.run RankThreeMinimum.solve f z
  | .inr z => CubicBoundaryEscape.checked f z.data.normal z.data.resolution

theorem complete (f : Objective 4) (h : Interior f) (finite : boundary f≠.unbounded) :
    ∃ z,check f z=true := by
  obtain ⟨irr,d,j,one,pos,zero,near⟩ := h
  by_cases iso : NoSingularPlane f ℂ
  · obtain ⟨z,hz⟩ := CubicIntervalCertificate.isolated_complete f d j one pos zero near irr iso
    exact ⟨.inr z,hz⟩
  · have hc := boundary_cop f ⟨irr,d,j,one,pos,zero,near⟩ finite
    obtain ⟨z,hz⟩ := exists_certificate f hc
      (CubicPolyhedralSingularCone.witness f (CubicTwoControlCones.singular_plane f irr iso))
    exact ⟨.inl z,decide_eq_true hz⟩

private theorem good (f : Objective 4) : Good RankThreeMinimum.solve f := by
  intro A h; exact RankThreeMinimum.solve_correct f A (by omega)

theorem sound (f : Objective 4) (hc : copositive f) (z : Witness) (ok : check f z=true) :
    Correct (evaluate f) nonneg (act f z) := by
  cases z with
  | inr s => exact CubicIntervalCertificate.sound f s ok
  | inl w =>
    have H : CubicCriticalTail.passes f w := of_decide_eq_true ok
    cases w with
    | inl p => exact tail_correct RankThreeMinimum.solve f (good f) hc p.1 p.2 H
    | inr v => exact fiber_correct RankThreeMinimum.solve f (good f) (fun _ => good _) hc H

def solve (f : Objective 4) (h : Interior f) :=
  if finite : boundary f=.unbounded then .unbounded
  else act f (Encodable.choose (complete f h finite))
attribute [local irreducible] act boundary
theorem solve_correct (f : Objective 4) (h : Interior f) :
    Correct (evaluate f) nonneg (solve f h) := by
  unfold solve; split <;> rename_i e
  · have bd := fac f; rw [e] at bd
    intro b; obtain ⟨x,hx,lt⟩ := bd b; exact ⟨x,((faces_spec ..).mp hx).1,lt⟩
  · exact sound f (boundary_cop f h e) _ (Encodable.choose_spec (complete f h e))

/-- A four-generator chart may use either the geometric interior theorem or a
rational critical-direction theorem. Selection runs on finite rational data. -/
def LocalClass (f : Objective 4) := Interior f ∨ (copositive f ∧ rationalWitness f)
private theorem class_complete (f : Objective 4) (h : LocalClass f) (e : boundary f≠.unbounded) :
    ∃ z,check f z=true := by
  rcases h with hi|⟨hc,hw⟩
  · exact complete f hi e
  · obtain ⟨z,hz⟩ := exists_certificate f hc hw
    exact ⟨.inl z,decide_eq_true hz⟩
def combined (f : Objective 4) (h : LocalClass f) :=
  if e : boundary f=.unbounded then .unbounded else act f (Encodable.choose (class_complete f h e))
theorem combined_correct (f : Objective 4) (h : LocalClass f) :
    Correct (evaluate f) nonneg (combined f h) := by
  unfold combined; split <;> rename_i e
  · have bd := fac f; rw [e] at bd
    intro b; obtain ⟨x,hx,lt⟩ := bd b; exact ⟨x,((faces_spec ..).mp hx).1,lt⟩
  · exact sound f (h.elim (fun hi => boundary_cop f hi e) And.left) _ (Encodable.choose_spec (class_complete f h e))

open CubicOrthantReduction IntegerMonoidCover OneRecessionDirection RationalProjection
def Chart (k : ℕ) (f : Objective k) := if e : k=4 then
    (CubicBoundedRadical.four (e ▸ f)=none → LocalClass (e ▸ f)) else k≤3
def localRun (k : ℕ) (f : Objective k) (h : Chart k f) : Answer (Fin k → ℕ) := by
  by_cases e : k=4
  · subst k
    apply transport TernaryQuadratic.toNatPoint
    exact match eq : CubicBoundedRadical.four f with
      | some a => a
      | none => combined f ((by simpa only [Chart,dif_pos rfl] using h :
          CubicBoundedRadical.four f=none → LocalClass f) eq)
  · exact RankThreeMinimum.localSolve k f

attribute [local irreducible] combined CubicBoundedRadical.four
theorem local_correct (k : ℕ) (f : Objective k) (h : Chart k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f h) := by
  by_cases e : k=4
  · subst k; simp only [localRun,dif_pos rfl]
    apply TernaryQuadratic.toNat_correct; split <;> rename_i eq
    · have H := CubicBoundedRadical.four_correct f; rw [eq] at H; exact H
    · exact combined_correct f _
  · simp only [localRun,dif_neg e]
    exact RankThreeMinimum.local_correct _ _ (by simpa only [Chart,dif_neg e] using h)

def optimize {n : ℕ} (f : Objective n) (A : HPoly n)
    (h : ∀ c∈cover A,Chart c.rays.length (pullback c f)) :=
  CubicFourCharts.collect Chart localRun f (cover A) h

theorem original {n : ℕ} (f : Objective n) (A : HPoly n) (h) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (optimize f A h) := by
  simpa only [optimize,(cover_correct A).2] using CubicFourCharts.collect_correct _ _ local_correct f _ h

end CubicFourInterior

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicFourInterior.boundary_cop,
    `CubicFourInterior.complete,
    `CubicFourInterior.sound,
    `CubicFourInterior.solve_correct,
    `CubicFourInterior.combined_correct,
    `CubicFourInterior.local_correct,
    `CubicFourInterior.original]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
