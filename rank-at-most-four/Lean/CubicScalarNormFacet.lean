import CubicFourBoundaryLocus

/-! The sheared normal coordinate at an irrational one-sided facet. -/
namespace CubicScalarNormFacet
open CubicPolyhedra CubicSingularJoins CubicFourBoundaryLocus CubicSurfaceField
open CubicSurfaceChart CubicSurfaceClassification CubicSurfaceNodes CubicRationalEnvelope
open CubicBoundaryEscape CubicSecondOrder TernaryLeading Filter Topology
abbrev V4 (K : Type*) := Vec 4 K
noncomputable abbrev liftR (v : V4 ℚ) : V4 ℝ := (algebraMap ℚ ℝ) ∘ v
noncomputable def height (k : Fin 4) (v x : V4 ℝ) := x k/v k
noncomputable def foot (k : Fin 4) (v x : V4 ℝ) := x-height k v x • v

private theorem cc (f : Objective 4) : Continuous (fun x : V4 ℝ => cubic f castQ x) := by
  simp_rw [←same_form]; exact form_cont f

private theorem ch (k : Fin 4) (v : V4 ℝ) : Continuous (height k v) :=
  (continuous_apply k).div_const _
private theorem cf (k : Fin 4) (v : V4 ℝ) : Continuous (foot k v) :=
  continuous_id.sub ((ch k v).smul continuous_const)

theorem real_identity (f : Objective 4) (d : V4 ℝ) [NumberField (coordField d)]
    (k : Fin 4) (dz : d k=0) (v : V4 ℚ) (κ : ℚ)
    (E : (coordField d × ℚ) ≃ₗ[ℚ] V4 ℚ)
    (co : ∀ z t,E (z,t)=traceMap d z+t • v)
    (shape : ∀ z t,cubic f castQ (E (z,t))=κ*Algebra.norm ℚ z+
      t^2*polar f castQ v (traceMap d z)+t^3*cubic f castQ v) :
    v k≠0 ∧ ∀ x : V4 ℝ,let t := height k (liftR v) x; let w := foot k (liftR v) x
      cubic f castQ x=cubic f castQ w+t^2*polar f castQ (liftR v) w+t^3*cubic f castQ (liftR v) := by
  have tk (z : coordField d) : traceMap d z k=0 := by
    change Algebra.trace ℚ (coordField d) (z*coord d k)=0
    rw [show coord d k=0 from Subtype.ext dz,mul_zero,map_zero]
  have ex (z : coordField d) (t : ℚ) : E (z,t) k=t*v k := by
    rw [co]; change traceMap d z k+t*v k=_; rw [tk,zero_add]
  have vk : v k≠0 := by
    intro zero
    obtain ⟨⟨z,t⟩,ht⟩ := E.surjective (1 : V4 ℚ)
    have h := ex z t; rw [ht,zero,mul_zero] at h; exact one_ne_zero h
  refine ⟨vk,?_⟩
  let D := CubicGeometricRadical.directionForm f (liftR v)
  have cd : Continuous D := D.continuous_of_finiteDimensional
  have dense : DenseRange (liftR : V4 ℚ → V4 ℝ) := DenseRange.piMap (fun _ : Fin 4 => Rat.denseRange_cast)
  intro x
  refine dense.induction_on (p:=fun x => cubic f castQ x=cubic f castQ (foot k (liftR v) x)+
    (height k (liftR v) x)^2*D (foot k (liftR v) x)+(height k (liftR v) x)^3*cubic f castQ (liftR v)) x ?_ ?_
  · exact isClosed_eq (cc f) ((((cc f).comp (cf k _)).add (((ch k _).pow 2).mul
      (cd.comp (cf k _)))).add (((ch k _).pow 3).mul continuous_const))
  intro q
  obtain ⟨⟨z,t⟩,rfl⟩ := E.surjective q
  have ht : height k (liftR v) (liftR (E (z,t)))=(t:ℝ) := by
    change (E (z,t) k:ℝ)/(v k:ℝ)=t
    rw [ex]; push_cast; exact mul_div_cancel_right₀ _ (by exact_mod_cast vk)
  have hw : foot k (liftR v) (liftR (E (z,t)))=liftR (traceMap d z) := by
    unfold foot; rw [ht,co]; ext i
    change ((traceMap d z i+t*v i:ℚ):ℝ)-(t:ℝ)*(v i:ℝ)=(traceMap d z i:ℝ)
    push_cast; ring
  change cubic f castQ _=cubic f castQ _+_^2*polar f castQ _ _+_^3*cubic f castQ _
  rw [ht,hw]
  have pure : cubic f castQ (traceMap d z)=κ*Algebra.norm ℚ z := by simpa [co] using shape z 0
  have eq := congrArg (algebraMap ℚ ℝ) (shape z t)
  rw [←pure] at eq
  simpa only [map_add,map_mul,map_pow,cubic_cast,polar_cast] using eq

theorem positive_neighborhood (f : Objective 4) (cop : copositive f) (k : Fin 4) (d v : V4 ℝ)
    (dz : d k=0) (pos : ∀ i,i≠k → 0<d i) (vk : v k≠0)
    (couple : 0<polar f castQ v d)
    (shape : ∀ x,let t := height k v x; let w := foot k v x
      cubic f castQ x=cubic f castQ w+t^2*polar f castQ v w+t^3*cubic f castQ v) :
    ∀ᶠ x in 𝓝 d,0≤cubic f castQ x := by
  have td : height k v d=0 := by simp [height,dz]
  have wd : foot k v d=d := by simp [foot,td]
  have region : ∀ᶠ x in 𝓝 d,∀ i,0≤foot k v x i := by
    apply eventually_all.mpr; intro i; by_cases eq : i=k
    · subst i; apply Filter.Eventually.of_forall; intro x
      change 0≤x k-(x k/v k)*v k
      rw [div_mul_cancel₀ _ vk,sub_self]
    · have hp : 0<foot k v d i := by rw [wd]; exact pos i eq
      exact (((continuous_apply i).comp (cf k v)).continuousAt.eventually (lt_mem_nhds hp)).mono
        (fun _ h => h.le)
  let D := CubicGeometricRadical.directionForm f v
  have cd : Continuous D := D.continuous_of_finiteDimensional
  have pc : Continuous (fun x => D (foot k v x)+height k v x*cubic f castQ v) :=
    (cd.comp (cf k v)).add ((ch k v).mul continuous_const)
  have atd : 0<D (foot k v d)+height k v d*cubic f castQ v := by simpa [td,wd,D,CubicGeometricRadical.directionForm] using couple
  filter_upwards [region,pc.continuousAt.eventually (lt_mem_nhds atd)] with x hx h
  have cost := cop _ hx
  rw [same_form] at cost
  change 0<polar f castQ v (foot k v x)+height k v x*cubic f castQ v at h
  rw [shape x]
  nlinarith only [cost,mul_nonneg (sq_nonneg (height k v x)) h.le]

/-- The zero of a rational linear coupling on the real ray propagates to
its whole coordinate facet through the three independent conjugates. -/
theorem zero_on_facet (f : Objective 4) (d : V4 ℝ) (v : V4 ℚ) (k : Fin 4)
    (env : conjugateSpan d=LinearMap.ker (LinearMap.proj k : V4 ℂ →ₗ[ℂ] ℂ))
    (zero : polar f castQ (liftR v) d=0) :
    ∀ w : V4 ℝ,w k=0 → polar f castQ (liftR v) w=0 := by
  let β := polar f castQ ((algebraMap ℚ (coordField d)) ∘ v) (coord d)
  have zb : β=0 := Subtype.ext ((polar_cast (algebraMap (coordField d) ℝ) f _ _).trans zero)
  let L := CubicGeometricRadical.directionForm f ((algebraMap ℚ ℂ) ∘ v)
  have sub : conjugateSpan d≤LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,rfl⟩
    have eq := polar_cast φ f ((algebraMap ℚ (coordField d)) ∘ v) (coord d)
    have maps : φ ∘ (algebraMap ℚ (coordField d)) ∘ v=(algebraMap ℚ ℂ) ∘ v := by
      ext i; simp [Function.comp_def]
    change φ β=_ at eq; rw [zb,map_zero,maps] at eq; exact eq.symm
  intro w wk
  have mem : Complex.ofRealHom ∘ w∈conjugateSpan d := by
    rw [env]; change (w k:ℂ)=0; simp [wk]
  apply Complex.ofRealHom.injective
  rw [polar_cast,map_zero]
  change polar f castQ (Complex.ofRealHom ∘ liftR v) _=0
  have mapv : Complex.ofRealHom ∘ liftR v=(algebraMap ℚ ℂ) ∘ v := by ext i; simp [liftR,Function.comp_def]
  rw [mapv]; exact sub mem

/-- A global scalar split in the leading part. The arbitrary constant, linear
and quadratic terms of the sparse objective are independent of this definition. -/
def ScalarLeading (f : Objective 4) : Prop :=
  ∃ (k : Fin 4) (v : V4 ℚ) (a : ℚ),v k≠0 ∧ 0<a ∧
    ∀ x : V4 ℝ,cubic f castQ x=cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3

private theorem scalar_sign (f : Objective 4) (cop : copositive f)
    (k : Fin 4) (d v : V4 ℝ) (a : ℝ) (vk : v k≠0) (dz : d k=0)
    (pos : ∀ i,i≠k → 0<d i) (sg : singular f d)
    (id : ∀ x,cubic f castQ x=cubic f castQ (foot k v x)+a*(x k)^3) : 0≤a := by
  let X (t : ℝ) := t • d+(v k)⁻¹ • v
  have hk (t : ℝ) : X t k=1 := by change t*d k+(v k)⁻¹*v k=1; simp [dz,vk]
  have reg : ∀ᶠ t : ℝ in atTop,∀ i,0≤X t i := by
    apply eventually_all.mpr; intro i; by_cases equal : i=k
    · subst i; exact Filter.Eventually.of_forall (fun t => (hk t).symm ▸ zero_le_one)
    · apply eventually_atTop.mpr; refine ⟨-((v k)⁻¹*v i)/d i,fun t h => ?_⟩
      have bound := (div_le_iff₀ (pos i equal)).mp h
      change 0≤t*d i+(v k)⁻¹*v i; linarith
  obtain ⟨t,ht⟩ := reg.exists
  have footX : foot k v (X t)=t • d := by
    have H : height k v (X t)=(v k)⁻¹ := by simp [height,hk]
    simp [foot,H,X]
  have c := cop _ ht
  have c0 : cubic f castQ (t • d)=0 := by
    rw [←same_form]; change form f (fun i => t*d i)=0
    rw [form_scale,same_form,value_at_singular f d sg,mul_zero]
  rw [same_form,id,footX,c0,hk] at c; simpa using c

private noncomputable def projection (k : Fin 4) (v : V4 ℝ) : V4 ℝ →ₗ[ℝ] Vec 3 ℝ where
  toFun x := fun i => foot k v x (k.succAbove i)
  map_add' x y := by ext i; simp [foot,height,add_div,add_mul]; ring
  map_smul' t x := by ext i; simp [foot,height,smul_eq_mul]; ring

theorem zero_scalar_radical (f : Objective 4) (k : Fin 4) (v : V4 ℝ) (vk : v k≠0)
    (shape : ∀ x,cubic f castQ x=cubic f castQ (foot k v x)) :
    ∃ a,CubicBoundedRadical.four f=some a := by
  let L := projection k v
  apply CubicLinearFactor.three_forms_four f L (fun q => cubic f castQ (k.insertNth 0 q))
  intro x; rw [shape x]; congr 1
  ext i
  refine k.succAboveCases ?_ (fun l => ?_) i
  · simp [foot,height,div_mul_cancel₀ _ vk]
  · simp [L,projection]

attribute [local irreducible] CubicBoundedRadical.four

def FacetSplit (f : Objective 4) : Prop :=
  ∃ (d : V4 ℝ) (_ : NumberField (coordField d)) (k : Fin 4) (v : V4 ℚ) (a : ℚ),
    d k=0 ∧ Module.finrank ℚ (coordField d)=3 ∧
    LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d) ∧
    face d ∧ singular f d ∧ v k≠0 ∧ 0<a ∧
    ∀ x : V4 ℝ,cubic f castQ x=cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3

theorem at_facet (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (no : CubicBoundedRadical.four f=none) (cop : copositive f) (iso : NoSingularPlane f ℂ)
    (d : V4 ℝ) [NumberField (coordField d)] (k : Fin 4) (dz : d k=0) (hd : face d)
    (sg : singular f d) (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d))
    (degenerate : ¬∀ u : V4 ℝ,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) :
    ∃ (v : V4 ℚ) (b : ℚ),v k≠0 ∧ 0<b ∧
      ∀ x : V4 ℝ,cubic f castQ x=cubic f castQ (foot k (liftR v) x)+(b:ℝ)*(x k)^3 := by
  classical
  have ds : singular f (coord d) := (map_singular (algebraMap (coordField d) ℝ) f _).mp sg
  obtain ⟨a,v,κ,E,_,_,_,co,_,shape⟩ := norm_chart f d deg irr ind (fun φ => (map_singular φ f _).mpr ds)
  obtain ⟨vk,realid⟩ := real_identity f d k dz v κ E co shape
  have vr : liftR v k≠0 := by change (v k:ℝ)≠0; exact_mod_cast vk
  obtain ⟨env,uniq⟩ := facet_envelope d deg ind k dz
  have pos (i) (h : i≠k) := lt_of_le_of_ne (hd.1 i).1 (Ne.symm (uniq i h))
  have curv := facet_curvature f cop d sg k dz pos
  by_cases high : 0<polar f castQ (liftR v) d
  · obtain ⟨j,one⟩ := hd.2
    have near := positive_neighborhood f cop k d _ dz pos vr high realid
    obtain ⟨_,_,_,_,ord⟩ := isolated_field f j d one (value_at_singular f d sg) near irr iso
    exact (degenerate ord).elim
  have vanish := zero_on_facet f d v k env (le_antisymm (le_of_not_gt high) (curv _))
  let b : ℚ := cubic f castQ v/(v k)^3
  have coeff : (b:ℝ)=cubic f castQ (liftR v)/(liftR v k)^3 := by
    simp only [b,Rat.cast_div,Rat.cast_pow]; rw [←cubic_cast (algebraMap ℚ ℝ)]; rfl
  have split (x : V4 ℝ) : cubic f castQ x=cubic f castQ (foot k (liftR v) x)+(b:ℝ)*(x k)^3 := by
    have kz : foot k (liftR v) x k=0 := by change x k-(x k/liftR v k)*liftR v k=0; rw [div_mul_cancel₀ _ vr,sub_self]
    rw [realid x]
    rw [vanish _ kz,mul_zero,add_zero,coeff]; unfold height; ring
  have nonneg := scalar_sign f cop k d (liftR v) b vr dz pos sg split
  have bn : b≠0 := by
    intro z
    obtain ⟨ans,ok⟩ := zero_scalar_radical f k _ vr (fun x => by simpa [z] using split x)
    rw [no] at ok; contradiction
  exact ⟨v,b,vk,lt_of_le_of_ne (by exact_mod_cast nonneg) (Ne.symm bn),split⟩

theorem geometry_or_facet_split (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (no : CubicBoundedRadical.four f=none) : CubicFourSearch.Geometry f ∨ FacetSplit f := by
  classical
  rcases geometry_or_exception f irr with done|⟨cop,iso,d,hd,sg,bd,nr,_,u,out,le⟩
  · exact Or.inl done
  obtain ⟨k,dz⟩ := bd
  obtain ⟨nf,deg,ind⟩ := facet_cubic_field f cop irr iso d hd ⟨k,dz⟩ sg nr
  letI := nf
  obtain ⟨v,b,vk,bp,split⟩ := at_facet f irr no cop iso d k dz hd sg deg ind (fun ord => (not_lt_of_ge le) (ord u out))
  exact Or.inr ⟨d,nf,k,v,b,dz,deg,ind,hd,sg,vk,bp,split⟩

theorem geometry_or_split (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (no : CubicBoundedRadical.four f=none) : CubicFourSearch.Geometry f ∨ ScalarLeading f := by
  refine (geometry_or_facet_split f irr no).imp_right ?_
  rintro ⟨_,_,k,v,a,_,_,_,_,_,rest⟩; exact ⟨k,v,a,rest⟩

open IntegerMonoidCover CubicOrthantReduction EndToEndManuscriptVerification in
theorem raw_complete {m n} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cs : PolyCoeffs n) (rank : recessionRank A≤4)
    (residual : ∀ c∈cover (matrixInequalities A b),∀ e : c.rays.length=4,
      let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
      CubicBoundedRadical.four f=none → Irreducible (leading f : Poly 4 ℚ) →
      (¬Irreducible (leading f : Poly 4 ℂ) ∨ ScalarLeading f) → CubicFourSearch.Geometry f) :
    ∃ N,∀ k≥N,∃ a,CubicFourSearch.fromCoeffs A b cs k=some a := by
  apply CubicLinearFactor.raw_complete A b cs rank
  intro c hc e; dsimp only; intro no ir
  let f : Objective 4 := e ▸ pullback c (coeffsToObjective cs)
  by_cases abs : Irreducible (leading f : Poly 4 ℂ)
  · exact (geometry_or_split f abs no).elim id (fun s => residual c hc e no ir (Or.inr s))
  · exact residual c hc e no ir (Or.inl abs)

end CubicScalarNormFacet

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicScalarNormFacet.real_identity,
    `CubicScalarNormFacet.positive_neighborhood,
    `CubicScalarNormFacet.zero_on_facet,
    `CubicScalarNormFacet.zero_scalar_radical,
    `CubicScalarNormFacet.geometry_or_facet_split,
    `CubicScalarNormFacet.geometry_or_split,
    `CubicScalarNormFacet.raw_complete]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
