import CubicSurfaceClassification

/-! Trace coordinates, rational transverse shear and the original orthant lattice. -/
namespace CubicSurfaceChart
open CubicPolyhedra CubicSingularJoins CubicSurfaceNodes CubicSurfaceField
open CubicSurfaceClassification CubicGeometricRadical CubicRationalEnvelope NumberField
abbrev V := Vec 4

private theorem split_shear {K : Type*} [Field K] [CharZero K] (f : Objective 4)
    (u v w : V K) (hu : singular f u) (hv : singular f v) (hw : singular f w)
    (nz : cubic f castQ (u+v+w) ≠ 0) (l : V K →ₗ[K] K) (h₁ : l u=0) (h₂ : l v=0)
    (h₃ : l w=0) (p : V K) (hp : l p=1) :
    ∃ t : V K,l t=1 ∧ ∀ a b c : K, polar f castQ (a • u+b • v+c • w) t=0 := by
  let k := cubic f castQ (u+v+w)
  let A := mixed f v w p / k
  let B := mixed f u w p / k
  let C := mixed f u v p / k
  refine ⟨p-(A • u+B • v+C • w),by simp [hp,h₁,h₂,h₃],?_⟩
  intro a b c
  let x := a • u+b • v+c • w
  let D := directionForm f x
  have diff (z : V K) (sg : singular f z) : D z = cubic f castQ (x+z)-cubic f castQ x := by
    have e := expansion f castQ x z 1
    change cubic f castQ (x+(1:K) • z)=_ at e
    simp only [one_smul,one_mul,one_pow,sg x,value_at_singular f z sg,add_zero] at e
    change polar f castQ x z=_; linear_combination -e
  have tri := triangle f u v w hu hv hw
  have dx : cubic f castQ x=a*b*c*k := tri a b c
  have du : D u=b*c*k := by
    have e : x+u=(a+1) • u+b • v+c • w := by simp [x,add_smul]; abel
    rw [diff _ hu,e,tri,dx]; dsimp [k]; ring
  have dv : D v=a*c*k := by
    have e : x+v=a • u+(b+1) • v+c • w := by simp [x,add_smul]; abel
    rw [diff _ hv,e,tri,dx]; dsimp [k]; ring
  have dw : D w=a*b*k := by
    have e : x+w=a • u+b • v+(c+1) • w := by simp [x,add_smul]; abel
    rw [diff _ hw,e,tri,dx]; dsimp [k]; ring
  change D (p-(A • u+B • v+C • w))=0
  have dp : D p=_ := triangle_polar f u v w p hu hv hw a b c
  simp only [map_sub,map_add,map_smul,smul_eq_mul,dp,du,dv,dw,A,B,C]
  field_simp [show k≠0 from nz]; ring

noncomputable def traceMap (d : V ℝ) : coordField d →ₗ[ℚ] V ℚ where
  toFun z i := Algebra.trace ℚ _ (z*coord d i)
  map_add' x y := by ext i; simp [add_mul,map_add]
  map_smul' q x := by ext i; simp [smul_mul_assoc]

private noncomputable abbrev castV (x : V ℚ) : V ℂ := (algebraMap ℚ ℂ) ∘ x

private theorem retract_form (r : ℂ →ₗ[ℚ] ℚ) 
    (l : V ℚ →ₗ[ℚ] ℚ) (L : V ℂ →ₗ[ℂ] ℂ) (agree : ∀ x : V ℚ,L (castV x)=(l x:ℂ)) (w : V ℂ) :
    l (r ∘ w)=r (L w) := by
  let b := Pi.basisFun ℚ (Fin 4)
  let B := Pi.basisFun ℂ (Fin 4)
  have basis (j) : castV (b j)=B j := by
    ext i; simp [castV,b,B,Function.comp_def,Pi.basisFun_apply,Pi.single_apply,apply_ite]
  have D (j) : L (B j) = (l (b j):ℂ) := basis j ▸ agree (b j)
  have mult (c : ℚ) (z : ℂ) : r (z*(c:ℂ))=r z*c := by
    simpa [Algebra.smul_def,mul_comm] using r.map_smul c z
  have h := congrArg l (b.sum_repr (r ∘ w))
  have h' := congrArg L (B.sum_repr w)
  rw [←h,←h']
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,D,mult,Function.comp_apply,b,B]

private theorem trace_column (d : V ℝ) [NumberField (coordField d)]
    (e : Fin 3 ≃ (coordField d →ₐ[ℚ] ℂ)) (z : coordField d) :
    castV (traceMap d z) = ∑ i, (e i z) • ((e i).toRingHom ∘ coord d) := by
  funext j
  have h := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=z*coord d j)
  rw [←e.sum_comp (fun φ : coordField d →ₐ[ℚ] ℂ => φ (z*coord d j))] at h
  simpa [castV,traceMap,Finset.sum_apply] using h

/-- The cubic on the entire rational four-space after the transverse shear. -/
theorem norm_chart (f : Objective 4) (d : V ℝ) [NumberField (coordField d)]
    (deg : Module.finrank ℚ (coordField d)=3) (irr : Irreducible (leading f : Poly 4 ℂ))
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d))
    (sg : ∀ φ : coordField d →+* ℂ,singular f (φ ∘ coord d)) :
    ∃ (a : Point 4) (v : V ℚ) (κ : ℚ) (E : (coordField d × ℚ) ≃ₗ[ℚ] V ℚ),
      a≠0 ∧ κ≠0 ∧ conjugateSpan d=LinearMap.ker (equation (K:=ℂ) a) ∧ (∀ z t,E (z,t)=traceMap d z+t • v) ∧
      (∀ z t,equation a (E (z,t))=t) ∧
      ∀ z t,cubic f castQ (E (z,t)) = κ*Algebra.norm ℚ z +
        t^2*polar f castQ v (traceMap d z) + t^3*cubic f castQ v := by
  classical
  let F := coordField d
  let e : Fin 3 ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (by rw [AlgHom.card,deg])).symm
  let P (i : Fin 3) : V ℂ := (e i).toRingHom ∘ coord d
  have ps (i) : singular f (P i) := sg _
  have pi : LinearIndependent ℂ P :=
    ind.comp _ (RingHom.equivRatAlgHom.symm.injective.comp e.injective)
  have nk := triangle_nonzero f irr P pi ps
  have tr (z : F) : castV (traceMap d z) = (e 0 z) • P 0+(e 1 z) • P 1+(e 2 z) • P 2 := by
    rw [trace_column d e,Fin.sum_univ_three]
  let κ := cubic f castQ (traceMap d 1)
  have unit : (κ:ℂ) = cubic f castQ (P 0+P 1+P 2) := by
    rw [show (κ:ℂ)=cubic f castQ (castV (traceMap d 1)) from cubic_cast (algebraMap ℚ ℂ) f (traceMap d 1),tr]
    simp
  have norm (z : F) : cubic f castQ (traceMap d z)=κ*Algebra.norm ℚ z := by
    apply (algebraMap ℚ ℂ).injective
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ z
    rw [←e.prod_comp (fun φ : F →ₐ[ℚ] ℂ => φ z),Fin.prod_univ_three] at h
    rw [cubic_cast,show (algebraMap ℚ ℂ) ∘ traceMap d z=castV (traceMap d z) from rfl,tr,
      triangle f _ _ _ (ps 0) (ps 1) (ps 2),map_mul,h]
    change _=(κ:ℂ)*_; rw [unit]; ring
  obtain ⟨_,a,an,ker⟩ := integral_envelope d deg ind
  let L := equation (K:=ℂ) a
  have lp (i) : L (P i)=0 := by
    change P i ∈ LinearMap.ker (equation a)
    rw [←ker]; exact Submodule.subset_span ⟨(e i).toRingHom,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k,a k≠0 := by
    apply Classical.byContradiction
    intro none; apply an; funext i
    exact Classical.byContradiction (fun hi => none ⟨i,hi⟩)
  let p : V ℂ := (a k:ℂ)⁻¹ • (Pi.basisFun ℂ (Fin 4)) k
  have lp₁ : L p=1 := by
    have eb : L ((Pi.basisFun ℂ (Fin 4)) k)=(a k:ℂ) := by
      simp [L,equation,Pi.basisFun_apply,Pi.single_apply,mul_ite]
    change L (_ • _)=1
    rw [map_smul,eb,smul_eq_mul,inv_mul_cancel₀ (by exact_mod_cast hk)]
  obtain ⟨w,lw,kill⟩ := split_shear f _ _ _ (ps 0) (ps 1) (ps 2) nk L (lp 0) (lp 1) (lp 2) p lp₁
  obtain ⟨r,hr⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have fix (q : ℚ) : r q=q := LinearMap.congr_fun hr q
  let v : V ℚ := r ∘ w
  have agree (x : V ℚ) : L (castV x)=((equation (K:=ℚ) a x:ℚ):ℂ) := by
    simp [L,equation,castV,Function.comp_def]
  have av : equation a v=1 := by rw [show equation a v=r (L w) from retract_form r _ _ agree w,lw]; simpa using fix 1
  have pv (z : F) : polar f castQ (traceMap d z) v=0 := by
    let x := traceMap d z
    have h := retract_form r (directionForm f x) (directionForm f (castV x))
      (fun y => (polar_cast (algebraMap ℚ ℂ) f x y).symm) w
    change polar f castQ x v=r (polar f castQ (castV x) w) at h
    rw [h,tr,kill,map_zero]
  have atZ (z : F) : equation a (traceMap d z)=0 := by
    apply (algebraMap ℚ ℂ).injective
    change ((equation (K:=ℚ) a (traceMap d z):ℚ):ℂ)=_
    rw [←agree,tr,map_add,map_add,map_smul,map_smul,map_smul,lp,lp,lp]; simp
  have ti : Function.Injective (traceMap d) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have h := trace_column d e z
    rw [hz] at h
    have zero : ∑ i, e i z • P i=0 := by simpa [castV,Function.comp_def] using h.symm
    exact (e 0).injective (by simpa using Fintype.linearIndependent_iff.mp pi _ zero 0)
  let M : (F × ℚ) →ₗ[ℚ] V ℚ :=
    { toFun := fun (z,t) => traceMap d z+t • v
      map_add' := by rintro ⟨z,t⟩ ⟨y,s⟩; simp [add_smul]; abel
      map_smul' := by rintro q ⟨z,t⟩; simp [smul_add,smul_smul] }
  have outer (z : F) (t : ℚ) : equation a (M (z,t))=t := by
    change equation a (traceMap d z+t • v)=t
    simp [atZ,av]
  have mi : Function.Injective M := by
    rintro ⟨z,t⟩ ⟨y,s⟩ eq
    have et : t=s := (outer z t).symm.trans ((congrArg (equation a) eq).trans (outer y s))
    subst s
    exact Prod.ext (ti (add_right_cancel eq)) rfl
  let E := LinearEquiv.ofBijective M ⟨mi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℚ (F × ℚ)=Module.finrank ℚ (V ℚ) by
      rw [Module.finrank_prod,deg,Module.finrank_self,Module.finrank_fin_fun])).mp mi⟩
  refine ⟨a,v,κ,E,an,fun z => nk (unit.symm.trans (by simp [z])),ker,fun _ _ => rfl,outer,fun z t => ?_⟩
  have h := expansion f castQ (traceMap d z) v t
  change cubic f castQ (E (z,t))=_ at h
  rw [norm,pv,mul_zero,add_zero] at h
  exact h

/-- The coefficient of the outer square has positive value on the isolated real
axis. This excludes the zero-coupling residual at such an interior point. -/
theorem positive_coupling (f : Objective 4) (d : V ℝ) (a : Point 4) (v : V ℚ)
    (env : conjugateSpan d=LinearMap.ker (equation (K:=ℂ) a)) (av : equation a v=1)
    (ordinary : ∀ x,x ∉ Submodule.span ℝ {d} → 0<polar f castQ x d) :
    0<polar f castQ ((algebraMap ℚ ℝ) ∘ v) d := by
  apply ordinary
  let φ := Complex.ofRealHom.comp (algebraMap (coordField d) ℝ)
  have hm : φ ∘ coord d ∈ conjugateSpan d := Submodule.subset_span ⟨φ,rfl⟩
  rw [env] at hm
  have normD : equation a d=0 := by
    change (∑ i,(a i:ℂ)*(d i:ℂ))=0 at hm
    change (∑ i,(a i:ℝ)*d i)=0
    exact_mod_cast hm
  intro hx
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp hx
  have eq := congrArg (equation (K:=ℝ) a) h
  rw [map_smul,normD,smul_zero] at eq
  change 0=∑ i,(a i:ℝ)*(v i:ℝ) at eq
  change ∑ i,(a i:ℚ)*v i=1 at av
  have bad : (0:ℚ)=∑ i,(a i:ℚ)*v i := by exact_mod_cast eq
  exact zero_ne_one (bad.trans av)

private theorem linear_trace {K : Type*} [Field K] [CharZero K] (f : Objective 4)
    (u : V K) (v : V ℚ) (z : K) :
    polar f castQ v (fun i => Algebra.trace ℚ K (z*u i)) =
      Algebra.trace ℚ K (z*polar f castQ ((algebraMap ℚ K) ∘ v) u) := by
  let b := Pi.basisFun ℚ (Fin 4)
  let B := Pi.basisFun K (Fin 4)
  let l := directionForm f v
  let L := directionForm f ((algebraMap ℚ K) ∘ v)
  have e (i) : (algebraMap ℚ K) ∘ b i=B i := by
    ext j; simp [b,B,Function.comp_def,Pi.basisFun_apply,Pi.single_apply,apply_ite]
  have coeff (i) : L (B i)=(l (b i):K) := by
    have hh := polar_cast (algebraMap ℚ K) f v (b i)
    rw [e] at hh; exact hh.symm
  have hQ := congrArg l (b.sum_repr (fun i => Algebra.trace ℚ K (z*u i)))
  have hF := congrArg L (B.sum_repr u)
  change l (fun i => Algebra.trace ℚ K (z*u i))=Algebra.trace ℚ K (z*L u)
  rw [←hQ,←hF]
  simp only [map_sum,map_smul,Pi.basisFun_repr,coeff,Finset.mul_sum,smul_eq_mul,b,B]
  apply Finset.sum_congr rfl
  intro i _
  have factor : z*(u i*(l (b i):K))=l (b i) • (z*u i) := by
    simp [Algebra.smul_def]; ring
  rw [factor,map_smul]; change _=_*_; exact mul_comm _ _

/-- Every rational linear coupling in trace coordinates is a trace pairing.
Its coefficient is the same polar evaluated at the field-valued node. -/
theorem trace_coupling (f : Objective 4) (d : V ℝ) (v : V ℚ) (z : coordField d) :
    polar f castQ v (traceMap d z) = Algebra.trace ℚ _ (z*
      polar f castQ ((algebraMap ℚ (coordField d)) ∘ v) (coord d)) :=
  linear_trace f (coord d) v z

end CubicSurfaceChart

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceChart.norm_chart,
    `CubicSurfaceChart.positive_coupling,
    `CubicSurfaceChart.trace_coupling]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
