import CubicRegularBoundary
import CubicFacetTranslation
import CubicSupportedFacet
import CubicFourInterior
import EndToEndManuscriptVerification

/-! Finite runs on raw input. Every returned answer has unconditional
soundness. Exhaustion of the search bound is a separate result. -/
namespace CubicFourSearch
open CubicPolyhedra CubicOrthantReduction IntegerMonoidCover IntegerLineOptimizer
open CubicSingularJoins TernaryLeading CubicCriticalTail CubicSecondOrder
open CubicFiberReduction CubicBoundaryEscape CubicRegularBoundary
open CubicBoundaryComparison TernarySlices CubicSurfaceNodes OneRecessionDirection RationalProjection

inductive Sign
  | regular (p : ℕ × ℕ)
  | ray (v : Point 4)
  | monotone (v : Point 4)
deriving Encodable
def Sign.check (f : Objective 4) : Sign → Bool
  | .regular p => decide (admissible (pencil f) p)
  | .ray v => raySign f v
  | .monotone v => monotoneSign f v

theorem sign_sound (f : Objective 4) (z : Sign) (ok : z.check f=true)
    (finite : boundary f≠.unbounded) : copositive f := by
  cases z with
  | regular p => exact CubicRegularBoundary.boundary_cop f p (of_decide_eq_true ok) finite
  | ray v => exact ray_sound f v ok finite
  | monotone v => exact monotone_sound f v ok finite

abbrev StepCode := Point 4 × Point 4 × ℤ
def stepOf (c : StepCode) : CubicHalfspaceDescent.Step 4 := ⟨c.1,c.2.1,c.2.2⟩
def encodeStep (s : CubicHalfspaceDescent.Step 4) : StepCode := (s.normal,s.direction,s.bound)
def inSlab (f : Objective 4) (a : Point 4) (l h : ℤ) :=
  RankThreeMinimum.solve f (slab (rational a) l h (orthant 4))

inductive Witness
  | slabEscape (a : Point 4) (l h : ℤ)
  | halfspaces (codes : List StepCode)
  | negative (D : ℕ)
  | tail (sign : Sign) (w : CubicCriticalTail.Certificate 3)
  | interior (s : CubicIntervalCertificate.Data)
  | facet (s : CubicSupportedFacet.Witness)
  | translation (s : CubicFacetTranslation.Data 4)
deriving Encodable

def check (f : Objective 4) : Witness → Bool
  | .slabEscape a l h => decide (rational a≠0 ∧ inSlab f a l h=.unbounded)
  | .halfspaces ss => CubicHalfspaceDescent.accepts f (orthant 4) (ss.map stepOf)
  | .negative D => CubicRegularEnds.negativeGrid f D
  | .tail sign w => sign.check f && decide (CubicCriticalTail.passes f w)
  | .interior s => CubicIntervalCertificate.test f s
  | .facet z => CubicSupportedFacet.test f z.1 z.2
  | .translation s => CubicFacetTranslation.check f s

def act (f : Objective 4) : Witness → Answer (Point 4)
  | .slabEscape .. => .unbounded
  | .halfspaces ss => RankThreeMinimum.solve f (CubicHalfspaceDescent.finalDomain (orthant 4) (ss.map stepOf))
  | .negative _ => .unbounded
  | .tail _ w => CubicCriticalTail.run RankThreeMinimum.solve f w
  | .interior s => CubicBoundaryEscape.checked f s.data.normal s.data.resolution
  | .facet z => CubicSupportedFacet.run f z.2.data.resolution
  | .translation s => CubicFacetTranslation.atWidth f s.width

attribute [local irreducible] RankThreeMinimum.solve RankThreeMinimum.localSolve onUnion CubicBoundedRadical.four

theorem act_sound (f : Objective 4) (z : Witness) (ok : check f z=true)
    (finite : boundary f≠.unbounded) : Correct (evaluate f) nonneg (act f z) := by
  cases z with
  | slabEscape a l h =>
    obtain ⟨nz,esc⟩ := of_decide_eq_true ok
    have sm := slab_drop (rational a) nz (l:ℚ) h (orthant 4)
    have bd := RankThreeMinimum.solve_correct f (slab (rational a) l h (orthant 4)) (by omega)
    change Correct _ _ (inSlab f a l h) at bd; rw [esc] at bd
    intro B; obtain ⟨x,hx,lt⟩ := bd B
    exact ⟨x,(orthant_spec ..).mp ((slab_spec ..).mp hx).2,lt⟩
  | halfspaces codes =>
    simpa only [act,orthant_spec] using CubicHalfspaceDescent.accepted_correct f (orthant 4) _ ok
  | negative D => exact CubicRegularEnds.negative_correct f ok
  | interior s => exact CubicIntervalCertificate.sound f s ok
  | facet s => exact CubicSupportedFacet.sound f _ _ ok
  | translation s => exact CubicFacetTranslation.atWidth_correct f s ok
  | tail s w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact CubicFourInterior.sound f (sign_sound f s ok.1 finite) (.inl w) (decide_eq_true ok.2)

def probe (f : Objective 4) (fuel : ℕ) :=
  ((List.range fuel).filterMap (Encodable.decode (α:=Witness))).find? (check f)

theorem probe_eventual (f : Objective 4) (w : Witness) (ok : check f w=true) :
    ∃ N,∀ k≥N,∃ z,probe f k=some z := by
  refine ⟨Encodable.encode w+1,fun k hk => ?_⟩
  cases e : probe f k with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have mem : w∈((List.range k).filterMap (Encodable.decode (α:=Witness))) :=
      List.mem_filterMap.mpr ⟨_,List.mem_range.mpr (by omega : Encodable.encode w<k),Encodable.encodek w⟩
    unfold probe at e
    have fail := List.find?_eq_none.mp e w mem
    simp [ok] at fail

def searchFour (f : Objective 4) (fuel : ℕ) : Option (Answer (Point 4)) :=
  match CubicBoundedRadical.four f with
  | some a => some a
  | none => if boundary f=.unbounded then some .unbounded else (probe f fuel).map (act f)

theorem search_sound (f : Objective 4) (k : ℕ) (a) (ok : searchFour f k=some a) :
    Correct (evaluate f) nonneg a := by
  unfold searchFour at ok
  split at ok
  · rename_i r eq; cases ok; have H := CubicBoundedRadical.four_correct f; rwa [eq] at H
  · split at ok <;> rename_i eq
    · cases ok; have bd := onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
        (faces (fun _ : Fin 4 => (1:ℤ))) (faces_drop _)
      change Correct _ _ (boundary f) at bd; rw [eq] at bd
      intro H; obtain ⟨x,hx,lt⟩ := bd H; exact ⟨x,((faces_spec ..).1 hx).1,lt⟩
    · obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact act_sound _ _ (List.find?_some hz) eq

def NonnegativeSingular (f : Objective 4) := ∃ v : Point 4,nonneg v ∧ (∃ i,0<v i) ∧ singular f (castPoint v)
def OrdinaryFacet (f : Objective 4) := ∃ d : Space 3,Nonempty (NumberField (CubicSurfaceField.coordField d)) ∧
  (∀ i,0≤d i) ∧ (∃ i,0<d i) ∧ (∃ j,d j=0) ∧ singular f d ∧
  ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d
def Scalar (f : Objective 4) := ∃ j,∃ v : Point 4,0<v j ∧ ∃ a b c : ℚ,0<a ∧
  ∀ x : Point 4,nonneg x → a*(x j:ℚ)^2+b*(x j:ℚ)+c≤evaluate f x-evaluate f (x-v)
def Geometry (f : Objective 4) := copositive f → regular f ∨ CubicFourInterior.Interior f ∨
  (NonnegativeSingular f ∧ rationalWitness f) ∨ OrdinaryFacet f ∨ Scalar f ∨
  CubicHalfspaceDescent.reducibleInput f (orthant 4) ∨
  (∃ a : Point 4,∃ l h : ℤ,rational a≠0 ∧ inSlab f a l h=.unbounded) ∨
  (rationalWitness f ∧ ∃ v,monotoneSign f v=true)

theorem monotone_geometry (f : Objective 4) (rw : rationalWitness f)
    (checkable : ∃ v,monotoneSign f v=true) : Geometry f := by
  intro _
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rw,checkable⟩))))))

theorem slab_geometry (f : Objective 4) (a : Point 4) (l h : ℤ) (nz : rational a≠0)
    (esc : inSlab f a l h=.unbounded) : Geometry f := by
  intro _
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,l,h,nz,esc⟩))))))

private theorem tail_exists (f : Objective 4) (hc : copositive f) (hw : rationalWitness f)
    (s : Sign) (pass : s.check f=true) : ∃ z,check f z=true := by
  obtain ⟨w,h⟩ := exists_certificate f hc hw
  exact ⟨.tail s w,by simp [check,pass,h]⟩

private theorem rational_exists (f : Objective 4) (hc : copositive f)
    (ray : NonnegativeSingular f) (rw : rationalWitness f) : ∃ z,check f z=true := by
  obtain ⟨v,nn,nz,sg⟩ := ray
  exact tail_exists f hc rw (.ray v) (ray_complete f v nn nz sg hc)

theorem geometry_complete (f : Objective 4) (h : Geometry f) : ∃ z,check f z=true := by
  classical
  by_cases hc : copositive f
  · rcases h hc with reg|intr|⟨ray,rw⟩|axis|scalar|cuts|escape|monotone
    · obtain ⟨p,hp⟩ := CubicRegularBoundary.complete f hc reg
      apply tail_exists f hc _ (.regular p) (decide_eq_true hp)
      rintro ⟨x,hx⟩; exact (reg x hx.1 hx.2.1 hx.2.2.1).elim
    · obtain ⟨irr,d,j,one,pos,zero,near⟩ := intr
      by_cases iso : NoSingularPlane f ℂ
      · obtain ⟨s,hs⟩ := CubicIntervalCertificate.isolated_complete f d j one pos zero near irr iso
        exact ⟨.interior s,hs⟩
      · have locus := CubicSurfaceLocus.real_locus f zero near
        obtain ⟨U,du,sing,_⟩ := locus
        have sd := (sing d).mp du
        obtain ⟨R,ker⟩ := CubicTwoControlCones.plane_kernel f irr iso d j one sd
        obtain ⟨v,kv,nv,sv⟩ := CubicTwoControlCones.support_ray R d ((ker d).mpr sd) (fun i => (pos i).le)
        exact rational_exists f hc ⟨v,nv,⟨j,(sv j).mpr (pos j)⟩,(ker _).mp kv⟩
          (CubicPolyhedralSingularCone.witness f (CubicTwoControlCones.singular_plane f irr iso))
    · exact rational_exists _ hc ray rw
    · obtain ⟨d,⟨nf⟩,nn,nz,face,sg,ord⟩ := axis
      letI := nf
      obtain ⟨S,s,ok⟩ := CubicSupportedFacet.field_complete f d nn nz face sg ord
      exact ⟨.facet (S,s),ok⟩
    · obtain ⟨j,v,vj,a,b,c,ha,lower⟩ := scalar
      obtain ⟨s,ok⟩ := CubicFacetTranslation.eventually_checks f j v vj a b c ha lower
      exact ⟨.translation s,ok⟩
    · obtain ⟨ss,pass⟩ := CubicHalfspaceDescent.found f (orthant 4) cuts
      have eq : (ss.map encodeStep).map stepOf=ss := by simp [List.map_map,Function.comp_def,encodeStep,stepOf]
      refine ⟨.halfspaces (ss.map encodeStep),?_⟩; change CubicHalfspaceDescent.accepts _ _ _=true
      rwa [eq]
    · obtain ⟨a,l,h,nz,pass⟩ := escape
      exact ⟨.slabEscape a l h,decide_eq_true ⟨nz,pass⟩⟩
    · obtain ⟨rw,v,ok⟩ := monotone
      exact tail_exists f hc rw (.monotone v) ok
  · unfold copositive at hc; push_neg at hc; obtain ⟨x,nn,lt⟩ := hc
    have nz : x≠0 := by
      rintro rfl; have z := form_scale f (0 : Space 3) 0; simp at z
      exact (not_lt_of_ge (le_of_eq z.symm)) lt
    obtain ⟨r,rp,u,hu,eq⟩ := CubicRegularBoundary.normalize x nn nz
    rw [eq,form_scale] at lt
    obtain ⟨D,pass⟩ := CubicRegularEnds.negative_exists f hu (neg_of_mul_neg_right lt (pow_nonneg rp.le _))
    exact ⟨.negative D,pass⟩

attribute [local irreducible] boundary act probe

theorem search_complete (f : Objective 4) (g : CubicBoundedRadical.four f=none → Geometry f) :
    ∃ N,∀ k≥N,∃ a,searchFour f k=some a := by
  cases e : CubicBoundedRadical.four f with
  | some a => exact ⟨0,fun k _ => ⟨a,by unfold searchFour; rw [e]⟩⟩
  | none =>
    by_cases b : boundary f=.unbounded
    · exact ⟨0,fun k _ => ⟨.unbounded,by unfold searchFour; rw [e]; simp only [if_pos b]⟩⟩
    · obtain ⟨w,hw⟩ := geometry_complete f (g e)
      obtain ⟨N,hN⟩ := probe_eventual f w hw
      refine ⟨N,fun k hk => ?_⟩
      obtain ⟨z,hz⟩ := hN k hk
      exact ⟨act f z,by unfold searchFour; rw [e]; simp only [if_neg b,hz]; rfl⟩

def localSearch (k : ℕ) (f : Objective k) (fuel : ℕ) : Option (Answer (Fin k → ℕ)) := by
  by_cases e : k=4
  · subst k; exact (searchFour f fuel).map (transport TernaryQuadratic.toNatPoint)
  · exact if k≤3 then some (RankThreeMinimum.localSolve k f) else none

theorem local_sound (k : ℕ) (f : Objective k) (fuel : ℕ) (a) (ok : localSearch k f fuel=some a) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) a := by
  by_cases e : k=4
  · subst k; simp only [localSearch,dif_pos rfl] at ok
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact TernaryQuadratic.toNat_correct f (search_sound f fuel z hz)
  · simp only [localSearch,dif_neg e] at ok
    split at ok
    · cases ok; exact RankThreeMinimum.local_correct _ _ ‹k≤3›
    · contradiction

def Chart (k : ℕ) (f : Objective k) := if e : k=4 then
    CubicBoundedRadical.four (e ▸ f)=none → Geometry (e ▸ f) else k≤3

theorem local_complete (k : ℕ) (f : Objective k) (g : Chart k f) :
    ∃ N,∀ b≥N,∃ a,localSearch k f b=some a := by
  by_cases e : k=4
  · subst k
    obtain ⟨N,hn⟩ := search_complete f (by simpa only [Chart,dif_pos rfl] using g)
    refine ⟨N,fun b hb => ?_⟩
    obtain ⟨a,ha⟩ := hn b hb
    exact ⟨transport TernaryQuadratic.toNatPoint a,by simp [localSearch,ha]⟩
  · have sm : k≤3 := by simpa only [Chart,dif_neg e] using g
    exact ⟨0,fun b _ => ⟨RankThreeMinimum.localSolve k f,by simp [localSearch,e,sm]⟩⟩

def collect {n} (f : Objective n) (fuel : ℕ) : List (Cell n) → Option (Answer (Point n))
  | [] => some .empty
  | c::cs => do
    let a ← localSearch c.rays.length (pullback c f) fuel
    let b ← collect f fuel cs
    pure (merge (evaluate f) (transport (param c.anchor c.rays) a) b)

theorem collect_sound {n} (f : Objective n) (fuel : ℕ) (cs : List (Cell n)) (a)
    (ok : collect f fuel cs=some a) : Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) a := by
  induction cs generalizing a with
  | nil => cases ok; simp [Correct]
  | cons c cs ih =>
    cases hl : localSearch c.rays.length (pullback c f) fuel with
    | none => simp [collect,hl] at ok
    | some l =>
      cases hr : collect f fuel cs with
      | none => simp [collect,hl,hr] at ok
      | some r =>
        simp [collect,hl,hr] at ok
        subst a
        have h : Correct (evaluate f) (fun x => c.contains x) (transport (param c.anchor c.rays) l) := by
          apply transport_correct (D:=fun _ => True)
          · simpa only [pullback_eval] using local_sound _ _ fuel _ hl
          · intro x; simp [Cell.contains]
        convert merge_correct h (ih _ hr) using 2
        simp [List.mem_cons,or_and_right,exists_or]

theorem collect_complete {n} (f : Objective n) (cs : List (Cell n))
    (g : ∀ c∈cs,Chart c.rays.length (pullback c f)) :
    ∃ N,∀ b≥N,∃ a,collect f b cs=some a := by
  induction cs with
  | nil => exact ⟨0,fun _ _ => ⟨_,rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨L,hL⟩ := local_complete _ _ (g c List.mem_cons_self)
    obtain ⟨R,hR⟩ := ih (fun d hd => g d (List.mem_cons_of_mem _ hd))
    refine ⟨max L R,fun b hb => ?_⟩
    obtain ⟨l,hl⟩ := hL b ((le_max_left ..).trans hb)
    obtain ⟨r,hr⟩ := hR b ((le_max_right ..).trans hb)
    exact ⟨merge (evaluate f) (transport (param c.anchor c.rays) l) r,by simp [collect,hl,hr]⟩

open EndToEndManuscriptVerification

/-- Raw rational matrix, right-hand side, sparse coefficient list, and a search budget.
An empty option means that some cell needs further work. -/
def fromCoeffs {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (fuel : ℕ) : Option (Answer (Point n)) :=
  collect (coeffsToObjective cs) fuel (cover (matrixInequalities A b))

theorem fromCoeffs_sound {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (fuel : ℕ) (a) (deg : ValidCubicCoeffs cs)
    (ok : fromCoeffs A b cs fuel=some a) :
    match a with
    | .empty => ∀ x : Point n,realPoint x∉realPolyhedron A b
    | .unbounded => ∀ B : ℝ,∃ x : Point n,realPoint x∈realPolyhedron A b ∧ evalIntReal (coeffsToMvPolynomial cs) x<B
    | .minimum x => realPoint x∈realPolyhedron A b ∧ ∀ y : Point n,realPoint y∈realPolyhedron A b →
        evalIntReal (coeffsToMvPolynomial cs) x≤evalIntReal (coeffsToMvPolynomial cs) y := by
  have h := collect_sound (coeffsToObjective cs) fuel (cover (matrixInequalities A b)) a ok
  have h : Correct (evaluate (coeffsToObjective cs)) (fun x => inPoly (matrixInequalities A b) (rational x)) a := by
    simpa only [(cover_correct _).2] using h
  cases a with
  | empty => exact fun x hx => h x ((lattice_mem_iff_inPoly ..).mp hx)
  | unbounded =>
    intro B; obtain ⟨k,hk⟩ := exists_nat_gt (-B)
    obtain ⟨x,hx,lt⟩ := h (-(k:ℚ))
    refine ⟨x,(lattice_mem_iff_inPoly ..).mpr hx,?_⟩
    rw [evalIntReal_eq_cast,←coeffsToObjective_eval cs deg]
    have t := (Rat.cast_lt (K:=ℝ)).mpr lt
    push_cast at t; linarith
  | minimum x =>
    refine ⟨(lattice_mem_iff_inPoly ..).mpr h.1,fun y hy => ?_⟩
    rw [evalIntReal_eq_cast,evalIntReal_eq_cast,←coeffsToObjective_eval cs deg,←coeffsToObjective_eval cs deg]
    exact_mod_cast h.2 y ((lattice_mem_iff_inPoly ..).mp hy)

/-- At rank at most four only the residual four-ray geometric classification
remains as a premise. All smaller cells and all successful radical tests terminate. -/
theorem fromCoeffs_complete {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (residual : ∀ c∈cover (matrixInequalities A b),∀ e : c.rays.length=4,
      let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
      CubicBoundedRadical.four f=none → Geometry f) :
    ∃ N,∀ k≥N,∃ a,fromCoeffs A b cs k=some a := by
  apply collect_complete; intro c hc
  unfold Chart; split <;> rename_i e
  · exact residual c hc e
  · have h := ((cover_correct _).1 c hc).2.2.2
    rw [←recessionRank_eq_rank] at h; omega

end CubicFourSearch

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicFourSearch.sign_sound,
    `CubicFourSearch.act_sound,
    `CubicFourSearch.probe_eventual,
    `CubicFourSearch.search_sound,
    `CubicFourSearch.geometry_complete,
    `CubicFourSearch.search_complete,
    `CubicFourSearch.local_sound,
    `CubicFourSearch.local_complete,
    `CubicFourSearch.collect_sound,
    `CubicFourSearch.collect_complete,
    `CubicFourSearch.fromCoeffs_sound,
    `CubicFourSearch.fromCoeffs_complete]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
