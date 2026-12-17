import CubicLinearFactor

/-! Geometric localization of the outstanding absolutely irreducible rank-four
case. Every normalized stationary point in this file refers to the cell orthant. -/
namespace CubicFourBoundaryLocus
open CubicPolyhedra CubicSingularJoins CubicCriticalTail CubicTwoControlCones
open CubicBoundaryEscape CubicSurfaceNodes CubicSurfaceField TernaryLeading
open CubicFourSearch Filter Topology CubicSecondOrder
abbrev V := Vec 4 ℝ
def RationalPoint (x : V) : Prop := ∃ q : Fin 4 → ℚ,∀ i,x i=(q i:ℝ)
def RationalStratum (f : Objective 4) (x : V) : Prop :=
  ∃ R : List (Fin 4 → ℚ),x∈kernelOf R ∧ ∀ y∈kernelOf R,singular f y

private def axis (i : Fin 4) (j : Fin 4) : ℚ := if j=i then 1 else 0
private theorem dot_axis (i : Fin 4) (x : V) : (∑ j,(axis i j:ℝ)*x j)=x i := by
  simp [axis,apply_ite Rat.cast,ite_mul]

theorem rational_line {f : Objective 4} {x : V} (j : Fin 4) (one : x j=1)
    (rat : RationalPoint x) (sg : singular f x) : RationalStratum f x := by
  obtain ⟨q,hq⟩ := rat
  let a (i : Fin 4) : Fin 4 → ℚ := fun k => axis i k-q i*axis j k
  let R := (List.finRange 4).map a
  have dot (i : Fin 4) (y : V) : (∑ k,(a i k:ℝ)*y k)=y i-(q i:ℝ)*y j := by
    simp only [a,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ←Finset.mul_sum,dot_axis]
  refine ⟨R,?_,?_⟩
  · intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rw [dot,one,hq i]; ring
  · intro y hy
    have eq : y=y j • x := by
      ext i; have hh := hy (a i) (by simp [R])
      change (∑ k,(a i k:ℝ)*y k)=0 at hh; rw [dot] at hh
      change y i=y j*x i; rw [hq i,mul_comm]; linarith
    intro w; rw [eq,(CubicIntervalCertificate.scale_polar ..).1,sg w,mul_zero]

theorem kernels_geometry (f : Objective 4)
    (strata : ∀ x,face x → singular f x → RationalStratum f x) : Geometry f := by
  intro hc
  by_cases reg : CubicRegularBoundary.regular f
  · exact Or.inl reg
  unfold CubicRegularBoundary.regular at reg; push_neg at reg
  obtain ⟨x,hx,_,diff⟩ := reg
  have sg : singular f x := fun w => (derivative_polar ..).symm.trans (diff w)
  obtain ⟨R,hR,all⟩ := strata x hx sg
  obtain ⟨v,hv,nv,supp⟩ := support_ray R x hR (fun i => (hx.1 i).1)
  obtain ⟨j,one⟩ := hx.2
  refine Or.inr (Or.inr (Or.inl ⟨⟨v,nv,⟨j,(supp j).mpr (one ▸ zero_lt_one)⟩,all _ hv⟩,?_⟩))
  apply CubicPolyhedralSingularCone.witness; apply cones_of_kernels
  intro x hx; exact strata x hx.1 (fun w => (derivative_polar ..).symm.trans (hx.2.2.1 w))

theorem plane_geometry (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (plane : ¬NoSingularPlane f ℂ) : Geometry f := by
  apply kernels_geometry; intro x hx sx
  obtain ⟨j,one⟩ := hx.2
  obtain ⟨R,eq⟩ := plane_kernel f irr plane x j one sx
  exact ⟨R,(eq x).mpr sx,fun y hy => (eq y).mp hy⟩

/-- The actual exceptional locus, including the failure of positive curvature
in a direction transverse to the algebraic boundary ray. -/
def Exceptional (f : Objective 4) : Prop :=
  copositive f ∧ NoSingularPlane f ℂ ∧ ∃ d : V,face d ∧ singular f d ∧
    (∃ j,d j=0) ∧ ¬RationalPoint d ∧ Nonempty (NumberField (coordField d)) ∧
    ∃ u,u∉Submodule.span ℝ {d} ∧ polar f castQ u d≤0

theorem geometry_or_exception (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ)) :
    Geometry f ∨ Exceptional f := by
  classical
  by_cases done : Geometry f
  · exact Or.inl done
  right
  have cop : copositive f := by by_contra h; exact done (fun hc => (h hc).elim)
  have iso : NoSingularPlane f ℂ := by by_contra p; exact done (plane_geometry f irr p)
  have bad : ∃ d : V,face d ∧ singular f d ∧ ¬RationalPoint d := by
    by_contra! cover
    apply done; apply kernels_geometry
    intro d hd sg; obtain ⟨j,one⟩ := hd.2
    exact rational_line j one (cover d hd sg) sg
  obtain ⟨d,hd,sg,irrpt⟩ := bad
  obtain ⟨j,one⟩ := hd.2
  have nf := finite_singular_field f j d one sg irr iso
  have boundary : ∃ i,d i=0 := by
    by_contra! ne
    have pos (i) : 0<d i := lt_of_le_of_ne (hd.1 i).1 (Ne.symm (ne i))
    have near : ∀ᶠ x : V in 𝓝 d,∀ i,0<x i := eventually_all.mpr
      (fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (pos i)))
    apply done; intro _
    refine Or.inr (Or.inl ⟨irr,d,j,one,pos,value_at_singular f d sg,?_⟩)
    filter_upwards [near] with x hx; rw [←same_form]
    exact cop x (fun i => (hx i).le)
  refine ⟨cop,iso,d,hd,sg,boundary,irrpt,nf,?_⟩
  by_contra! positive
  apply done; intro _
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d,nf,fun i => (hd.1 i).1,⟨j,one ▸ zero_lt_one⟩,
    boundary,sg,positive⟩)))

open IntegerLineOptimizer in
private theorem irrational_min (p : RatCubic) (r : ℝ) (irr : ¬∃ q : ℚ,(q:ℝ)=r)
    (zero : BinaryCriticalRays.form p 1 r=0)
    (near : ∀ᶠ t in 𝓝 r,0≤BinaryCriticalRays.form p 1 t) :
    ∀ t,BinaryCriticalRays.form p 1 t=0 := by
  by_cases nz : BinaryCriticalRays.Nonzero p
  · have loc : IsLocalMin (BinaryCriticalRays.form p 1) r := near.mono (fun t h => zero.le.trans h)
    have h := loc.hasDerivAt_eq_zero (BinaryCriticalRays.profile_derivative p r)
    obtain ⟨q,_,hq⟩ := BinaryCriticalRays.double_root p nz r
      (by simpa [BinaryCriticalRays.form,BinaryCriticalRays.cubic] using zero) h
    exact (irr ⟨q,hq⟩).elim
  · unfold BinaryCriticalRays.Nonzero at nz; push_neg at nz
    intro t; simp [BinaryCriticalRays.form,BinaryCriticalRays.cubic,nz]

private noncomputable abbrev Rvec {n} (q : Vec n ℚ) : Vec n ℝ := (algebraMap ℚ ℝ) ∘ q

/-- A copositive cubic with an irrational stationary point on a rational
affine pencil is stationary on the entire real pencil, in arbitrary dimension. -/
theorem irrational_pencil {n : ℕ} (f : Objective (n+1)) (cop : copositive f)
    (u v : Vec (n+1) ℚ) (r : ℝ) (irr : ¬∃ q : ℚ,(q:ℝ)=r)
    (nn : ∀ i,0≤(Rvec u+r • Rvec v) i) (sg : singular f (Rvec u+r • Rvec v)) :
    ∀ t : ℝ,singular f (Rvec u+t • Rvec v) := by
  have castR (q : ℚ) : (algebraMap ℚ ℝ) q=(q:ℝ) := rfl
  let Y (t : ℝ) := Rvec u+t • Rvec v
  have near : ∀ᶠ t in 𝓝 r,∀ i,0≤Y t i := by
    apply eventually_all.mpr; intro i
    by_cases z : v i=0
    · have pos := nn i
      change 0≤(u i:ℝ)+r*(v i:ℝ) at pos
      exact Filter.Eventually.of_forall (fun t => by
        change 0≤(u i:ℝ)+t*(v i:ℝ); simpa [z] using pos)
    · have vr : (v i:ℝ)≠0 := by exact_mod_cast z
      have pos : 0<(u i:ℝ)+r*(v i:ℝ) := by
        apply lt_of_le_of_ne (nn i); intro eq; apply irr
        change 0=(u i:ℝ)+r*(v i:ℝ) at eq
        refine ⟨-u i/v i,?_⟩; push_cast; apply (div_eq_iff vr).mpr; linarith
      exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (lt_mem_nhds pos)).mono (fun t h => le_of_lt h)
  let p : IntegerLineOptimizer.RatCubic := ⟨cubic f castQ v,polar f castQ v u,
    polar f castQ u v,cubic f castQ u⟩
  have line (t : ℝ) : cubic f castQ (Y t)=BinaryCriticalRays.form p 1 t := by
    have eq := expansion f (castQ : ℚ → ℝ) (Rvec u) (Rvec v) t
    change cubic f castQ (Y t)=_ at eq; rw [eq]
    simp only [p,BinaryCriticalRays.form,BinaryCriticalRays.cubic]
    rw [←cubic_cast (algebraMap ℚ ℝ),←cubic_cast (algebraMap ℚ ℝ),
      ←polar_cast (algebraMap ℚ ℝ),←polar_cast (algebraMap ℚ ℝ)]
    simp [castR]; ring
  have flat : ∀ t,cubic f castQ (Y t)=0 := by
    have root := value_at_singular f _ sg
    change cubic f castQ (Y r)=0 at root
    have all := irrational_min p r irr ((line r).symm.trans root) (near.mono (fun t h => by
      rw [←line,←same_form]; exact cop _ h))
    intro t; exact (line t).trans (all t)
  have zero (w : Vec (n+1) ℚ) (wn : ∀ i,0≤w i) (t : ℝ) :
      polar f castQ (Y t) (Rvec w)=0 := by
    let q : IntegerLineOptimizer.RatCubic := ⟨0,polar f castQ v w,mixed f u v w,polar f castQ u w⟩
    have val (s : ℝ) : polar f castQ (Y s) (Rvec w)=BinaryCriticalRays.form q 1 s := by
      have eq := quadratic_expansion f (Rvec u) (Rvec v) (Rvec v) (Rvec w) 1 s 0
      simp only [zero_smul,add_zero,one_smul] at eq
      change polar f castQ (Y s) (Rvec w)=_ at eq; rw [eq]
      simp only [q,BinaryCriticalRays.form,BinaryCriticalRays.cubic]
      simp only [Rvec,←polar_cast,←mixed_cast,castR]; ring
    apply (val t).trans
    apply irrational_min q r irr
    · exact (val r).symm.trans (sg _)
    · filter_upwards [near] with s hs; rw [←val,←derivative_polar]
      apply inward_nonneg f cop hs (fun i => by change 0≤(w i:ℝ); exact_mod_cast wn i)
      exact (same_form ..).trans (flat s)
  intro t w
  let L := CubicGeometricRadical.directionForm f (Y t)
  have basis (i : Fin (n+1)) : L ((Pi.basisFun ℝ (Fin (n+1))) i)=0 := by
    let e : Vec (n+1) ℚ := fun j => if j=i then 1 else 0
    have eq : (Pi.basisFun ℝ (Fin (n+1))) i=Rvec e := by
      ext j; simp [Pi.basisFun_apply,Pi.single_apply,Rvec,e,eq_comm,apply_ite]
    rw [eq]; exact zero e (fun j => by dsimp [e]; split <;> norm_num) t
  change L w=0
  rw [←(Pi.basisFun ℝ (Fin (n+1))).sum_repr w,map_sum]
  simp only [map_smul,basis,smul_zero,Finset.sum_const_zero]

theorem no_rational_pencil (f : Objective 4) (cop : copositive f)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (iso : NoSingularPlane f ℂ)
    (d : V) (hd : face d) (sg : singular f d) (nr : ¬RationalPoint d)
    (u v : Vec 4 ℚ) (r : ℝ) : d≠Rvec u+r • Rvec v := by
  classical
  intro eq
  have atcoord (i) : d i=(u i:ℝ)+r*(v i:ℝ) := congrFun eq i
  have irrational : ¬∃ q : ℚ,(q:ℝ)=r := by
    rintro ⟨q,rfl⟩; apply nr; refine ⟨fun i => u i+q*v i,fun i => ?_⟩
    simpa using atcoord i
  have nonzero : ∃ k,v k≠0 := by
    by_contra! h; exact nr ⟨u,fun i => by simpa [h] using atcoord i⟩
  obtain ⟨k,nonzero⟩ := nonzero
  obtain ⟨j,one⟩ := hd.2
  have vj : v j=0 := by
    by_contra bad; apply irrational
    refine ⟨(1-u j)/v j,?_⟩; push_cast
    apply (div_eq_iff (by exact_mod_cast bad)).mpr
    linarith only [atcoord j,one]
  have uj : (u j:ℝ)=1 := by simpa [one,vj] using (atcoord j).symm
  let Y (s : Fin 5) := Rvec u+(s.val:ℝ) • Rvec v
  let Z (s : Fin 5) := Complex.ofRealHom ∘ Y s
  have sg' := irrational_pencil f cop u v r irrational (eq ▸ fun i => (hd.1 i).1) (eq ▸ sg)
  have normalized (s : Fin 5) : Z s j=1 := by
    have yy : Y s j=1 := by change (u j:ℝ)+(s.val:ℝ)*(v j:ℝ)=1; simp [vj,uj]
    exact (congrArg Complex.ofRealHom yy).trans (map_one _)
  have injective : Function.Injective Z := by
    intro i l h
    have hh := congrArg Complex.re (congrFun h k)
    change (u k:ℝ)+(i.val:ℝ)*(v k:ℝ)=(u k:ℝ)+(l.val:ℝ)*(v k:ℝ) at hh
    apply Fin.ext; exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast nonzero : (v k:ℝ)≠0) (add_left_cancel hh))
  have cap := (independent f irr iso j Z normalized injective (fun s =>
    (map_singular Complex.ofRealHom f (Y s)).mpr (sg' s.val))).fintype_card_le_finrank
  simp [Vec] at cap

open NumberField in
theorem facet_embeddings (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (iso : NoSingularPlane f ℂ) (d : V) [NumberField (coordField d)]
    (j k : Fin 4) (one : d j=1) (zero : d k=0) (sg : singular f d) :
    LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d) ∧
      Module.finrank ℚ (coordField d)≤3 := by
  classical
  let X (φ : coordField d →+* ℂ) := φ ∘ coord d
  have hj : coord d j=1 := Subtype.ext one
  have hk : coord d k=0 := Subtype.ext zero
  have inj : Function.Injective X := by
    intro φ ψ eq
    apply (RingHom.equivRatAlgHom : (_ →+* ℂ) ≃ (_ →ₐ[ℚ] ℂ)).injective
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩; exact congrFun eq i
  have ds : singular f (coord d) := (map_singular (algebraMap (coordField d) ℝ) f _).mp sg
  have ind := independent f irr iso j X (fun φ => by simp [X,Function.comp_def,hj]) inj
    (fun φ => (map_singular φ f _).mpr ds)
  refine ⟨ind,?_⟩
  let S := Submodule.span ℂ (Set.range X)
  let P : Vec 4 ℂ →ₗ[ℂ] ℂ := LinearMap.proj k
  have incl : S≤LinearMap.ker P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,rfl⟩; change φ (coord d k)=0; simp [hk]
  have proper : S≠⊤ := by
    intro he
    have bad := incl (show (1 : Vec 4 ℂ)∈S from he ▸ Submodule.mem_top)
    exact one_ne_zero (show (1:ℂ)=0 from bad)
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  change Module.finrank ℂ (Submodule.span ℂ (Set.range X))<_ at cap
  rw [finrank_span_eq_card ind,Embeddings.card] at cap
  have small : Module.finrank ℚ (coordField d)<4 := by simpa [Vec] using cap
  omega

theorem facet_cubic_field (f : Objective 4) (cop : copositive f)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (iso : NoSingularPlane f ℂ)
    (d : V) (hd : face d) (bd : ∃ k,d k=0) (sg : singular f d) (nr : ¬RationalPoint d) :
    ∃ _ : NumberField (coordField d),Module.finrank ℚ (coordField d)=3 ∧
      LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d) := by
  classical
  obtain ⟨j,one⟩ := hd.2
  obtain ⟨k,zero⟩ := bd
  obtain ⟨nf⟩ := finite_singular_field f j d one sg irr iso
  letI := nf
  obtain ⟨ind,cap⟩ := facet_embeddings f irr iso d j k one zero sg
  refine ⟨nf,?_,ind⟩
  have bad : ∃ i,¬∃ q : ℚ,(q:ℝ)=d i := by
    by_contra! rational
    choose q hq using rational; exact nr ⟨q,fun i => (hq i).symm⟩
  obtain ⟨i,irrational⟩ := bad
  let θ := coord d i
  let v : Fin 2 → coordField d := ![1,θ]
  have li : LinearIndependent ℚ v := by
    apply LinearIndependent.pair_iff.mpr
    intro a b eq
    have h := congrArg (fun z : coordField d => (z:ℝ)) eq
    change (a:ℝ)*1+(b:ℝ)*d i=0 at h
    by_cases z : b=0
    · subst b; simp at h; exact ⟨by exact_mod_cast h,rfl⟩
    · apply False.elim; apply irrational
      refine ⟨-a/b,?_⟩; push_cast; apply (div_eq_iff (by exact_mod_cast z)).mpr
      linarith only [h,mul_comm (b:ℝ) (d i)]
  have low := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at low
  by_contra! notthree
  have deg : Module.finrank ℚ (coordField d)=2 := by omega
  let B := basisOfLinearIndependentOfCardEqFinrank li (by simp [deg])
  have base (l : Fin 2) : B l=v l := by simp [B]
  let u (l : Fin 4) := B.repr (coord d l) 0
  let w (l : Fin 4) := B.repr (coord d l) 1
  apply no_rational_pencil f cop irr iso d hd sg nr u w (d i)
  ext l
  have eq := B.sum_repr (coord d l)
  rw [Fin.sum_univ_two,base,base] at eq
  have h := congrArg (fun z : coordField d => (z:ℝ)) eq
  change (u l:ℝ)*1+(w l:ℝ)*d i=d l at h
  change d l=(u l:ℝ)+d i*(w l:ℝ)
  linarith only [h,mul_comm (w l:ℝ) (d i)]

/-- Three real conjugate nodes on the same orthant face would force both signs
of the product on that face. -/
theorem supported_triangle (f : Objective 4) (cop : copositive f) (d y z : V)
    (nn : ∀ i,0≤d i) (support : ∀ i,d i=0 → y i=0 ∧ z i=0)
    (sd : singular f d) (sy : singular f y) (sz : singular f z) :
    cubic f castQ (d+y+z)=0 := by
  let W (i : Fin 4) := (|y i|+|z i|)/d i
  let T := (∑ i,W i)+1
  have pos (i) : 0≤W i := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (nn i)
  have tp : 0<T := by dsimp [T]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => pos i)]
  have bound (i) : |y i|+|z i|≤T*d i := by
    by_cases zero : d i=0
    · simp [zero,(support i zero).1,(support i zero).2]
    · apply (div_le_iff₀ (lt_of_le_of_ne (nn i) (Ne.symm zero))).mp
      have h := Finset.single_le_sum (s:=Finset.univ) (f:=W) (fun i _ => pos i) (Finset.mem_univ i)
      change W i≤(∑ j,W j)+1; linarith
  have p := cop (T • d+(1:ℝ) • y+(1:ℝ) • z) (fun i => by
    change 0≤T*d i+1*y i+1*z i
    linarith only [bound i,neg_le_abs (y i),neg_le_abs (z i)])
  have m := cop (T • d+(1:ℝ) • y+(-1:ℝ) • z) (fun i => by
    change 0≤T*d i+1*y i+(-1)*z i
    linarith only [bound i,neg_le_abs (y i),le_abs_self (z i)])
  rw [same_form,triangle f d y z sd sy sz] at p m
  by_contra nz
  rcases lt_or_gt_of_ne nz with neg|post
  · exact (not_lt_of_ge p) (by simpa using mul_neg_of_pos_of_neg tp neg)
  · exact (not_lt_of_ge m) (by simpa using neg_neg_of_pos (mul_pos tp post))

open NumberField in
theorem facet_signature (f : Objective 4) (cop : copositive f)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (d : V) [NumberField (coordField d)]
    (nn : ∀ i,0≤d i) (sg : singular f d) (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d)) :
    InfinitePlace.nrRealPlaces (coordField d)=1 := by
  classical
  let F := coordField d
  let inc : F →+* ℂ := Complex.ofRealHom.comp (algebraMap F ℝ)
  have ir : ComplexEmbedding.IsReal inc := by
    apply ComplexEmbedding.isReal_iff.mpr; ext t; simp [inc,ComplexEmbedding.conjugate_coe_eq]
  let R := {φ : F →+* ℂ // ComplexEmbedding.IsReal φ}
  let origin : R := ⟨inc,ir⟩
  by_contra nr
  have count := InfinitePlace.card_add_two_mul_card_eq_rank F
  change Module.finrank ℚ F=3 at deg
  change InfinitePlace.nrRealPlaces F≠1 at nr
  have cr : Fintype.card R=3 := by
    rw [show Fintype.card R=InfinitePlace.nrRealPlaces F from InfinitePlace.card_real_embeddings F]
    omega
  let e₀ := (Fintype.equivFinOfCardEq cr).symm
  let e := (Equiv.swap 0 (e₀.symm origin)).trans e₀
  have first : e 0=origin := by simp [e]
  let X (i : Fin 3) := (e i).val ∘ coord d
  let Y (i : Fin 3) := (e i).property.embedding ∘ coord d
  have ds : singular f (coord d) := (map_singular (algebraMap F ℝ) f _).mp sg
  have ys (i) : singular f (Y i) := (map_singular _ f _).mpr ds
  have xs (i) : singular f (X i) := (map_singular _ f _).mpr ds
  have castY (i l) : (Y i l:ℂ)=X i l := (e i).property.coe_embedding_apply _
  have yd : Y 0=d := by
    funext l; apply Complex.ofReal_injective; rw [castY]
    change (e 0).val (coord d l)=_
    rw [first]; rfl
  have supported (l) (h : d l=0) : Y 1 l=0 ∧ Y 2 l=0 := by
    have z : coord d l=0 := Subtype.ext h
    simp [Y,Function.comp_def,z]
  have no := supported_triangle f cop d (Y 1) (Y 2) nn supported sg (ys 1) (ys 2)
  rw [←yd] at no
  have equality : Complex.ofRealHom ∘ (Y 0+Y 1+Y 2)=X 0+X 1+X 2 := by
    funext l; simp only [Function.comp_apply,Pi.add_apply,map_add]
    change (Y 0 l:ℂ)+(Y 1 l:ℂ)+(Y 2 l:ℂ)=_
    rw [castY,castY,castY]
  have z := congrArg Complex.ofRealHom no
  rw [cubic_cast,map_zero,equality] at z
  exact triangle_nonzero f irr X (ind.comp _ (Subtype.val_injective.comp e.injective)) xs z

open CubicSurfaceClassification CubicSurfaceChart CubicRationalEnvelope in
theorem facet_norm_chart (f : Objective 4) (cop : copositive f)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (iso : NoSingularPlane f ℂ)
    (d : Vec 4 ℝ) (hd : face d) (bd : ∃ k,d k=0) (sg : singular f d) (nr : ¬RationalPoint d) :
    ∃ (_ : NumberField (coordField d)) (a : Point 4) (v : Vec 4 ℚ) (κ : ℚ)
      (E : (coordField d × ℚ) ≃ₗ[ℚ] Vec 4 ℚ),
      Module.finrank ℚ (coordField d)=3 ∧ NumberField.InfinitePlace.nrRealPlaces (coordField d)=1 ∧ a≠0 ∧ κ≠0 ∧
      conjugateSpan d=LinearMap.ker (equation (K:=ℂ) a) ∧
      (∀ z t,E (z,t)=traceMap d z+t • v) ∧ (∀ z t,equation a (E (z,t))=t) ∧
      ∀ z t,cubic f castQ (E (z,t))=κ*Algebra.norm ℚ z+
        t^2*polar f castQ v (traceMap d z)+t^3*cubic f castQ v := by
  obtain ⟨nf,deg,ind⟩ := facet_cubic_field f cop irr iso d hd bd sg nr
  letI := nf
  have ds : singular f (coord d) := (map_singular (algebraMap (coordField d) ℝ) f _).mp sg
  obtain ⟨a,v,κ,E,rest⟩ := norm_chart f d deg irr ind (fun φ => (map_singular φ f _).mpr ds)
  exact ⟨nf,a,v,κ,E,deg,facet_signature f cop irr d (fun i => (hd.1 i).1) sg deg ind,rest⟩

open CubicSurfaceClassification NumberField in
theorem facet_envelope (d : V) [NumberField (coordField d)]
    (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d))
    (k : Fin 4) (zero : d k=0) :
    conjugateSpan d=LinearMap.ker (LinearMap.proj k : Vec 4 ℂ →ₗ[ℂ] ℂ) ∧
      ∀ i,i≠k → d i≠0 := by
  classical
  let P (j : Fin 4) : Vec 4 ℂ →ₗ[ℂ] ℂ := LinearMap.proj j
  have incl (j : Fin 4) (z : d j=0) : conjugateSpan d≤LinearMap.ker (P j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,rfl⟩; change φ (coord d j)=0; rw [show coord d j=0 from Subtype.ext z,map_zero]
  have proper : LinearMap.ker (P k)≠⊤ := by
    intro eq; have h : (1 : Vec 4 ℂ)∈LinearMap.ker (P k) := eq ▸ Submodule.mem_top
    exact one_ne_zero (show (1:ℂ)=0 from h)
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  have cap' : Module.finrank ℂ (LinearMap.ker (P k))<4 := by simpa [Vec] using cap
  have dim := finrank_span_eq_card ind
  rw [Embeddings.card,deg] at dim
  change Module.finrank ℂ (conjugateSpan d)=3 at dim
  have eq : conjugateSpan d=LinearMap.ker (P k) := Submodule.eq_of_le_of_finrank_le
    (incl k zero) ((Nat.le_of_lt_succ cap').trans_eq dim.symm)
  refine ⟨eq,?_⟩
  intro i ne zi
  let x : Vec 4 ℂ := fun l => if l=i then 1 else 0
  have inK : x∈LinearMap.ker (P k) := (if_neg (Ne.symm ne) : x k=0)
  have bad := incl i zi (x:=x) (eq ▸ inK)
  exact one_ne_zero ((if_pos rfl : x i=1).symm.trans (show x i=0 from bad))

theorem facet_curvature (f : Objective 4) (cop : copositive f) (d : V) (sg : singular f d)
    (k : Fin 4) (z : d k=0) (pos : ∀ i,i≠k → 0<d i) : ∀ y,0≤polar f castQ y d := by
  have one_side (y : V) (yk : 0≤y k) : 0≤polar f castQ y d := by
    have region : ∀ᶠ t : ℝ in atTop,∀ i,0≤y i+t*d i := by
      apply eventually_all.mpr; intro i; by_cases e : i=k
      · subst i; simpa [z] using (Filter.Eventually.of_forall (p:=fun _ : ℝ => 0≤y k) (fun _ => yk) : ∀ᶠ _ : ℝ in atTop,0≤y k)
      · apply eventually_atTop.mpr; refine ⟨-y i/d i,fun t ht => ?_⟩
        have bound := (div_le_iff₀ (pos i e)).mp ht; linarith
    by_contra! neg
    obtain ⟨t,ht,large⟩ := (region.and (eventually_gt_atTop (cubic f castQ y/(-polar f castQ y d)))).exists
    have cost := cop (fun i => y i+t*d i) ht
    rw [same_form,expansion,sg,value_at_singular f d sg] at cost
    have h := (div_lt_iff₀ (neg_pos.mpr neg)).mp large
    linarith only [h,cost,mul_neg t (polar f castQ y d)]
  intro y
  by_cases good : 0≤y k
  · exact one_side y good
  · have h := one_side ((-1:ℝ) • y) (by change 0≤-1*y k; linarith)
    rw [(CubicIntervalCertificate.scale_polar f y d (-1)).1] at h
    norm_num at h; exact h

open CubicSurfaceChart in
theorem scalar_coupling (f : Objective 4) (d : V) [NumberField (coordField d)] (v : Vec 4 ℚ)
    (semidef : ∀ y,0≤polar f castQ y d) :
    0<polar f castQ (Rvec v) d ∨ ∀ z,polar f castQ v (traceMap d z)=0 := by
  by_cases pos : 0<polar f castQ (Rvec v) d
  · exact Or.inl pos
  right
  let β := polar f castQ ((algebraMap ℚ (coordField d)) ∘ v) (coord d)
  have eq : (β:ℝ)=polar f castQ (Rvec v) d := polar_cast (algebraMap (coordField d) ℝ) f _ _
  have zero : β=0 := Subtype.ext (eq.trans (le_antisymm (le_of_not_gt pos) (semidef _)))
  intro z; rw [trace_coupling]
  change Algebra.trace ℚ (coordField d) (z*β)=0
  rw [zero,mul_zero,map_zero]

end CubicFourBoundaryLocus

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicFourBoundaryLocus.rational_line,
    `CubicFourBoundaryLocus.kernels_geometry,
    `CubicFourBoundaryLocus.plane_geometry,
    `CubicFourBoundaryLocus.geometry_or_exception,
    `CubicFourBoundaryLocus.irrational_pencil,
    `CubicFourBoundaryLocus.no_rational_pencil,
    `CubicFourBoundaryLocus.facet_embeddings,
    `CubicFourBoundaryLocus.facet_cubic_field,
    `CubicFourBoundaryLocus.supported_triangle,
    `CubicFourBoundaryLocus.facet_signature,
    `CubicFourBoundaryLocus.facet_norm_chart,
    `CubicFourBoundaryLocus.facet_envelope,
    `CubicFourBoundaryLocus.facet_curvature,
    `CubicFourBoundaryLocus.scalar_coupling]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
