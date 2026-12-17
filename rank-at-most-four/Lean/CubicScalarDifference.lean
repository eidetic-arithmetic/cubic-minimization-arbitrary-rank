import CubicScalarNormFacet

namespace CubicScalarDifference
open CubicPolyhedra CubicSingularJoins CubicScalarNormFacet CubicSurfaceField
open CubicSurfaceOrthant CubicDifferences OneRecessionDirection RationalProjection
open TernaryLeading TernaryQuadratic QuadraticPullback CubicCriticalTail TernarySlices

/-- Exact signed difference in the oriented lattice direction from a positive
scalar leading split. All lower-degree couplings enter through a rational row. -/
def DifferenceData (f : Objective 4) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) : Prop :=
  0<s k ∧ 0<a ∧ ∀ x : Point 4,evaluate f x-evaluate f (x-s)=
    a*((x k:ℚ)^3-((x k:ℚ)-(s k:ℚ))^3)-p.val x

theorem oriented_step (k : Fin 4) (v : Vec 4 ℚ) (vk : v k≠0) :
    ∃ s : Point 4,0<s k ∧ ∀ i,(s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ) := by
  let u : Vec 4 ℚ := fun i => v i/v k
  let s := integral u
  have uk : u k=1 := div_self vk
  have sk : (s k:ℚ)=(denominator u:ℚ) := by rw [show (s k:ℚ)=_ from integral_eq u k,uk,one_mul]
  have dp : 0<denominator u := Finset.prod_pos (fun i _ => (u i).den_pos)
  have ps : 0<s k := by exact_mod_cast (sk ▸ (by exact_mod_cast dp : (0:ℚ)<denominator u))
  have step (i) : (s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ) := by
    have eq : (s i:ℚ)=v i/v k*(s k:ℚ) := (integral_eq u i).trans (by rw [sk])
    exact_mod_cast eq
  exact ⟨s,ps,step⟩

/-- The first polar of a scalar split along its oriented integer shear is a square. -/
theorem split_polar (f : Objective 4) (k : Fin 4) (v : Vec 4 ℚ) (s : Point 4) (a : ℚ)
    (step : ∀ i,(s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ))
    (shape : ∀ x : V4 ℝ,cubic f castQ x=cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3)
    (x : V4 ℝ) : polar f castQ x (castPoint s)=3*(a:ℝ)*(s k:ℝ)*(x k)^2 := by
  let z (t : ℝ) : V4 ℝ := fun i => x i+t*(s i:ℝ)
  have fixed (t : ℝ) : foot k (liftR v) (z t)=foot k (liftR v) x := by
    ext i
    change (x i+t*(s i:ℝ))-(x k+t*(s k:ℝ))/(v k:ℝ)*(v i:ℝ)=x i-x k/(v k:ℝ)*(v i:ℝ)
    rw [step i]; ring
  have h (t : ℝ) := expansion f castQ x (castPoint s) t
  have inc (t : ℝ) : t*polar f castQ x (castPoint s)+t^2*polar f castQ (castPoint s) x+
      t^3*cubic f castQ (castPoint s)=(a:ℝ)*((x k+t*(s k:ℝ))^3-(x k)^3) := by
    have eq := h t
    change cubic f castQ (z t)=_ at eq
    rw [shape (z t),fixed,shape x] at eq
    change _+(a:ℝ)*(x k+t*(s k:ℝ))^3=_ at eq
    linear_combination -eq
  linear_combination inc 1 - (1/3)*inc (-1) - (1/6)*inc 2

theorem split_sign (f : Objective 4) (k : Fin 4) (v : Vec 4 ℚ) (a : ℚ)
    (vk : v k≠0) (ap : 0<a) (shape : ∀ x : V4 ℝ,cubic f castQ x=
      cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3) :
    ∃ s,CubicRegularBoundary.monotoneSign f s=true := by
  obtain ⟨s,sk,step⟩ := oriented_step k v vk
  refine ⟨s,CubicRegularBoundary.monotone_complete f s ⟨k,sk⟩ (fun x _ => ?_)⟩
  rw [split_polar f k v s a step shape]
  positivity

theorem at_step (f : Objective 4) (k : Fin 4) (v : Vec 4 ℚ) (a : ℚ)
    (vk : v k≠0) (ap : 0<a) (shape : ∀ x : V4 ℝ,cubic f castQ x=
      cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3)
    (s : Point 4) (ps : 0<s k) (step : ∀ i,(s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ)) :
    ∃ p,DifferenceData f k s a p := by
  let X (x : Point 4) := fun i => (x i:ℝ)
  have invariant (x : Point 4) : foot k (liftR v) (X (x-s))=foot k (liftR v) (X x) := by
    ext i
    change (((x-s) i:ℤ):ℝ)-(((x-s) k:ℤ):ℝ)/(v k:ℝ)*(v i:ℝ)=_
    change _=(x i:ℝ)-(x k:ℝ)/(v k:ℝ)*(v i:ℝ)
    simp only [Pi.sub_apply,Int.cast_sub]
    rw [step i]; ring
  have lead (x : Point 4) : cubic f castQ (rational x)-cubic f castQ (rational (x-s))=
      a*((x k:ℚ)^3-((x k:ℚ)-(s k:ℚ))^3) := by
    apply (algebraMap ℚ ℝ).injective
    simp only [map_sub,map_mul,map_pow,cubic_cast]
    change cubic f castQ (X x)-cubic f castQ (X (x-s))=(a:ℝ)*((x k:ℝ)^3-((x k:ℝ)-(s k:ℝ))^3)
    rw [shape (X x),shape (X (x-s)),invariant]
    simp only [X,Pi.sub_apply,Int.cast_sub]; ring
  have low : IsQuadratic (lower f) := by
    rintro ⟨q,m⟩ mem
    have test := (List.mem_filter.mp mem).2
    cases m <;> trivial
  refine ⟨jet (lower f) (-s),ps,ap,fun x => ?_⟩
  have linear := jet_value (lower f) (-s) x low
  rw [delta_eval] at linear
  rw [lower_identity f x,lower_identity f (x-s)]
  simp only [←sub_eq_add_neg] at linear
  linarith only [linear,lead x]

theorem extract_at (f : Objective 4) (k : Fin 4) (v : Vec 4 ℚ) (a : ℚ)
    (vk : v k≠0) (ap : 0<a) (shape : ∀ x : V4 ℝ,cubic f castQ x=
      cubic f castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3) :
    ∃ s p,DifferenceData f k s a p := by
  classical
  obtain ⟨s,ps,step⟩ := oriented_step k v vk
  obtain ⟨p,h⟩ := at_step f k v a vk ap shape s ps step
  exact ⟨s,p,h⟩

theorem extract (f : Objective 4) (sp : ScalarLeading f) :
    ∃ k s a p,DifferenceData f k s a p := by
  obtain ⟨k,v,a,vk,ap,shape⟩ := sp
  obtain ⟨s,p,h⟩ := extract_at f k v a vk ap shape
  exact ⟨k,s,a,p,h⟩

theorem nonnegative_couplings (f : Objective 4) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) (data : DifferenceData f k s a p)
    (sign : ∀ i,i≠k → p.a i≤0) : CubicFourSearch.Geometry f := by
  obtain ⟨sk,ap,formula⟩ := data
  have pos : (0:ℚ)<s k := by exact_mod_cast sk
  intro _
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,s,sk,3*a*(s k:ℚ),
    -3*a*(s k:ℚ)^2-p.a k,a*(s k:ℚ)^3-p.b,by positivity,?_⟩))))
  intro x nn
  have rowcap : dot p.a (rational x)≤p.a k*(x k:ℚ) := by
    rw [dot,←Finset.add_sum_erase Finset.univ (fun i => p.a i*rational x i) (Finset.mem_univ k)]
    have h : ∑ i∈Finset.univ.erase k,p.a i*rational x i≤0 := Finset.sum_nonpos (fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (sign i (Finset.mem_erase.mp hi).1) (by change 0≤(x i:ℚ); exact_mod_cast nn i))
    change p.a k*(x k:ℚ)+_≤_; linarith
  rw [formula,TernaryQuadratic.Aff.val]
  linarith only [rowcap,show a*((x k:ℚ)^3-((x k:ℚ)-(s k:ℚ))^3)=
    3*a*(s k:ℚ)*(x k:ℚ)^2-3*a*(s k:ℚ)^2*(x k:ℚ)+a*(s k:ℚ)^3 by ring,
    show (-3*a*(s k:ℚ)^2-p.a k)*(x k:ℚ) = -3*a*(s k:ℚ)^2*(x k:ℚ)-p.a k*(x k:ℚ) by ring]

open CubicFourBoundaryLocus CubicSurfaceClassification in
theorem vanishing_row (d : Vec 4 ℝ) [NumberField (coordField d)] (k : Fin 4) (dz : d k=0)
    (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d))
    (a : Vec 4 ℚ) (zero : (∑ i,(a i:ℝ)*d i)=0) : ∀ i,i≠k → a i=0 := by
  let P : Vec 4 ℂ →ₗ[ℂ] ℂ := ∑ i,(a i:ℂ) • LinearMap.proj i
  have calcP (x : Vec 4 ℂ) : P x=∑ i,(a i:ℂ)*x i := by
    simp only [P,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  have eq : (∑ i,(a i:coordField d)*coord d i)=0 := by
    apply (algebraMap (coordField d) ℝ).injective
    simp only [map_sum,map_mul,map_zero]; exact zero
  have incl : conjugateSpan d≤LinearMap.ker P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,rfl⟩
    change P (φ ∘ coord d)=0
    have h := congrArg φ eq
    simpa only [calcP,map_sum,map_mul,map_ratCast,map_zero,Function.comp_apply] using h
  rw [(facet_envelope d deg ind k dz).1] at incl
  intro i ne
  let e : Vec 4 ℂ := fun l => if l=i then 1 else 0
  have inside : e∈LinearMap.ker (LinearMap.proj k : Vec 4 ℂ →ₗ[ℂ] ℂ) :=
    (if_neg (Ne.symm ne) : e k=0)
  have h : P e=0 := incl inside
  rw [calcP] at h; simpa [e,mul_ite] using h

open CubicFourBoundaryLocus in
theorem zero_slope_geometry (f : Objective 4) (k : Fin 4) (s : Point 4) (a : ℚ)
    (p : TernaryQuadratic.Aff 4) (data : DifferenceData f k s a p)
    (d : Vec 4 ℝ) [NumberField (coordField d)] (dz : d k=0)
    (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d))
    (zero : (∑ i,(p.a i:ℝ)*d i)=0) : CubicFourSearch.Geometry f :=
  nonnegative_couplings f k s a p data (fun i hi => (vanishing_row d k dz deg ind p.a zero i hi).le)

open CubicFourBoundaryLocus in
theorem geometry_or_nonzero_coupling (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (no : CubicBoundedRadical.four f=none) : CubicFourSearch.Geometry f ∨
    ∃ (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4) (d : Vec 4 ℝ)
      (_ : NumberField (coordField d)),DifferenceData f k s a p ∧
      Module.finrank ℚ (coordField d)=3 ∧ face d ∧ singular f d ∧ d k=0 ∧
      (∑ i,(p.a i:ℝ)*d i)≠0 ∧ ∃ i,i≠k ∧ 0<p.a i := by
  classical
  rcases geometry_or_facet_split f irr no with done|⟨d,nf,k,v,a,dz,deg,ind,face,sg,vk,ap,shape⟩
  · exact Or.inl done
  letI := nf
  by_cases rw : rationalWitness f
  · exact Or.inl (CubicFourSearch.monotone_geometry f rw (split_sign f k v a vk ap shape))
  obtain ⟨s,p,data⟩ := extract_at f k v a vk ap shape
  by_cases zero : (∑ i,(p.a i:ℝ)*d i)=0
  · exact Or.inl (zero_slope_geometry f k s a p data d dz deg ind zero)
  by_cases neg : ∀ i,i≠k → p.a i≤0
  · exact Or.inl (nonnegative_couplings f k s a p data neg)
  push_neg at neg; exact Or.inr ⟨k,s,a,p,d,nf,data,deg,face,sg,dz,zero,neg⟩

end CubicScalarDifference

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicScalarDifference.extract_at,
    `CubicScalarDifference.extract,
    `CubicScalarDifference.nonnegative_couplings,
    `CubicScalarDifference.vanishing_row,
    `CubicScalarDifference.zero_slope_geometry,
    `CubicScalarDifference.geometry_or_nonzero_coupling]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
