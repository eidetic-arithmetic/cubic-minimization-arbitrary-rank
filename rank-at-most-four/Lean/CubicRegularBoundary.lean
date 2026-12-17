import CubicBoundaryCertificate
import CubicHalfspaceDescent

/-! Certifying the leading sign by exact minimization on coordinate facets
and strict positivity of a single auxiliary cubic. -/
namespace CubicRegularBoundary
open CubicPolyhedra CubicRegularEnds CubicSecondOrder CubicCriticalTail
open TernaryLeading TernarySlices IntegerLineOptimizer CubicFiberReduction
open CubicBoundaryEscape CubicBoundaryComparison Filter Topology
variable {n : ℕ}

def homogeneous (f : Objective (n+1)) : Objective (n+1) :=
  f.filter fun p => match p.2 with | .cubic .. => true | _ => false

private theorem terms (f : Objective (n+1)) (x : Space n) :
    form (homogeneous f) x=form f x ∧ quad (homogeneous f) x=0 ∧
    derivH (homogeneous f) x 1=derivH f x 1 := by
  induction f with
  | nil => simp [homogeneous,form,quad,derivH]
  | cons p ps ih =>
    obtain ⟨c,m⟩ := p
    cases m <;> simp_all [homogeneous,form,quad,derivH,monH,monQ,jetTerm]

def pencil (f : Objective (n+1)) := shift (homogeneous f) 1
theorem pencil_spec (f : Objective (n+1)) (x : Space n) :
    form (pencil f) x=form f x ∧ quad (pencil f) x=derivH f x 1 := by
  have h := terms f x
  simp [pencil,shift_lead,shift_quad,h]

def regular (f : Objective (n+1)) := ∀ x,face x → form f x=0 → ¬∀ y,derivH f x y=0

theorem complete (f : Objective (n+1)) (hc : copositive f) (hr : regular f) :
    ∃ p,admissible (pencil f) p := by
  apply CubicSecondOrder.terminates
  · intro x hx; rw [(pencil_spec ..).1]; exact hc x hx
  · intro x hx hz
    rw [(pencil_spec ..).1] at hz
    rw [(pencil_spec ..).2]
    have nn (i) := (hx.1 i).1
    have ge := inward_nonneg f hc nn (u:=1) (fun i => zero_le_one) hz
    exact lt_of_le_of_ne ge (fun eq => hr x hx hz (inward_zero f hc nn hz eq.symm))

theorem normalize (x : Space n) (nn : ∀ i,0≤x i) (nz : x≠0) :
    ∃ r : ℝ,0<r ∧ ∃ u : Space n,face u ∧ x=fun i => r*u i := by
  classical
  let T := Finset.univ.image x
  have ne : T.Nonempty := Finset.univ_nonempty.image _
  let r := T.max' ne
  have top (i) : x i≤r := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have rp : 0<r := by
    by_contra! hr; exact nz (funext (fun i => le_antisymm ((top i).trans hr) (nn i)))
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (Finset.max'_mem T ne)
  refine ⟨r,rp,fun i => x i/r,⟨fun i => ⟨div_nonneg (nn i) rp.le,(div_le_one rp).2 (top i)⟩,j,?_⟩,?_⟩
  · change x j/r=1; rw [show x j=r from eq,div_self rp.ne']
  · funext i; field_simp

theorem strict_at (f : Objective (n+1)) {D : ℕ} (ok : CubicRegularEnds.gridCheck f D=true)
    (x : Space n) (nn : ∀ i,0≤x i) (nz : x≠0) : 0<form f x := by
  obtain ⟨r,rp,u,hu,eq⟩ := normalize x nn nz
  rw [eq,form_scale]
  have hd : 0<D := (of_decide_eq_true ok).1
  exact mul_pos (pow_pos rp _) ((by positivity : (0:ℝ)<1/(D:ℝ)).trans_le (CubicRegularEnds.grid_margin f ok hu))

/-- At a negative minimum on a coordinate box, movement in direction minus
one is feasible unless a coordinate vanishes. The sign of its derivative
contradicts the strict auxiliary cubic in the interior. -/
theorem negative_facet (f : Objective (n+1)) (p : ℕ × ℕ) (ok : admissible (pencil f) p)
    (negative : ¬copositive f) : ∃ u∈boundaryUnit n,form f u<0 := by
  classical
  unfold copositive at negative; push_neg at negative
  obtain ⟨x,nn,neg⟩ := negative
  let K := Set.Icc (0 : Space n) x
  have kx : x∈K := ⟨nn,le_rfl⟩
  obtain ⟨y,hy,miny⟩ := isCompact_Icc.exists_isMinOn ⟨x,kx⟩ (form_cont f).continuousOn
  have negy := (miny kx).trans_lt neg
  have nz : y≠0 := by
    rintro rfl
    have h := form_scale f (0 : Space n) 0
    simp at h; exact (not_lt_of_ge (le_of_eq h.symm)) negy
  have nh : ∃ i,y i=0 := by
    by_contra hn
    have pos (i) : 0<y i := lt_of_le_of_ne (hy.1 i) (fun eq => hn ⟨i,eq.symm⟩)
    have auxpos := strict_at _ ok y hy.1 nz
    rw [aux_formula,(pencil_spec ..).1,(pencil_spec ..).2] at auxpos
    have gh : 0<derivH f y 1 := by
      apply pos_of_mul_pos_right (a:=sumR y)
      · linarith only [auxpos,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p.1) negy.le]
      · exact Finset.sum_nonneg (fun i _ => hy.1 i)
    have near : ∀ᶠ t : ℝ in 𝓝 0,∀ i,t<y i := eventually_all.mpr (fun i => gt_mem_nhds (pos i))
    have bound : 0≤derivH f y (-1) := by
      apply ge_of_tendsto (derivative f y (-1)).tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds near] with t ht small
      have tp : 0<t := ht
      have feas : (fun i => y i+t*(-1 : Space n) i)∈K := by
        constructor <;> intro i
        · change 0≤y i+t*(-1); linarith [small i]
        · change y i+t*(-1)≤x i; linarith [hy.2 i]
      simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.mpr tp.le) (sub_nonneg.mpr (miny feas))
    have flip := deriv_mix f y (1 : Space n) 0 (-1)
    have vec : (fun i => (0:ℝ)+(-1)*(1 : Space n) i)=(-1 : Space n) := by ext; simp
    rw [vec] at flip
    linarith
  obtain ⟨j,hj⟩ := nh
  obtain ⟨r,rp,u,hu,eq⟩ := normalize y hy.1 nz
  have uj : u j=0 := (mul_eq_zero.mp ((congrFun eq j).symm.trans hj)).resolve_left rp.ne'
  have norm : ‖u‖=1 := by
    obtain ⟨k,hk⟩ := hu.2
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (hu.1 i).1]; exact (hu.1 i).2))
    simpa [hk] using norm_le_pi_norm u k
  refine ⟨u,⟨norm,fun i => (hu.1 i).1,j,uj⟩,?_⟩
  rw [eq,form_scale] at negy
  exact neg_of_mul_neg_right negy (pow_nonneg rp.le _)

attribute [local irreducible] RankThreeMinimum.solve onUnion

theorem finite_faces (f : Objective 4) (finite : boundary f≠.unbounded)
    (u : Space 3) (hu : u∈boundaryUnit 3) : 0≤form f u := by
  by_contra! lt
  have esc := facet_escape f hu lt
  have bd := onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
    (faces (fun _ : Fin 4 => (1:ℤ))) (faces_drop _)
  change Correct _ _ (boundary f) at bd
  cases eq : boundary f with
  | empty => rw [eq] at bd; obtain ⟨x,hx,_⟩ := esc 0; exact bd x hx
  | minimum y => rw [eq] at bd; obtain ⟨x,hx,lt⟩ := esc (evaluate f y); exact (not_lt_of_ge (bd.2 x hx)) lt
  | unbounded => exact finite eq

theorem boundary_cop (f : Objective 4) (p : ℕ × ℕ) (ok : admissible (pencil f) p)
    (finite : boundary f≠.unbounded) : copositive f := by
  by_contra neg
  obtain ⟨u,hu,lt⟩ := negative_facet f p ok neg
  exact (not_lt_of_ge (finite_faces f finite u hu)) lt

open CubicSingularJoins CubicBoundaryCertificate RationalPolynomialMesh CubicDifferences
open CubicBoundaryCertificate (Certificate)
open CubicHalfspaceDescent QuadraticPullback CubicOrthantReduction
def constantData (v : Point 4) : CubicBoundaryCertificate.Certificate := ⟨0,0,rational v,fun _ => [],[],fun _ => []⟩
def rayCheck (f : Objective 4) (v : Point 4) :=
  decide ((∀ i,0≤v i) ∧ (∃ i,0<v i) ∧ ∀ j,val (gradient f (constantData v) j) 0=0)

private theorem constant_eq (v : Point 4) : (fun i => value (coords (constantData v) i) 0)=castPoint v := by
  ext i; simp [constantData,coords,value,poly,castPoint,rational]

theorem ray_iff (f : Objective 4) (v : Point 4) : rayCheck f v=true ↔
    nonneg v ∧ (∃ i,0<v i) ∧ singular f (castPoint v) := by
  rw [rayCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨h,nz,grad⟩; refine ⟨h,nz,?_⟩
    rw [←constant_eq]; apply singular_of_gradient
    intro j; have z := congrArg (fun a : ℚ => (a:ℝ)) (grad j)
    simpa only [val_cast,Rat.cast_zero] using z
  · rintro ⟨h,nz,sg⟩; refine ⟨h,nz,fun j => ?_⟩
    have z := gradient_value f (constantData v) 0 j
    rw [constant_eq,sg] at z
    apply (Rat.cast_inj (α:=ℝ)).mp
    simpa only [val_cast,Rat.cast_zero] using z

def polarTerm (v : Point 4) (c : ℚ) : Monomial 4 → Objective 4
  | .cubic i j k => [(c*v i,.quadratic j k),(c*v j,.quadratic i k),(c*v k,.quadratic i j)]
  | _ => []
def polarPoly (f : Objective 4) (v : Point 4) := f.flatMap fun p => polarTerm v p.1 p.2

theorem polar_spec (f : Objective 4) (v : Point 4) (x : Space 3) :
    form (polarPoly f v) x=0 ∧ quad (polarPoly f v) x=polar f castQ x (castPoint v) := by
  induction f with
  | nil => simp [polarPoly,form,quad,polar,tri]
  | cons p ps ih =>
    obtain ⟨c,m⟩ := p
    change form (polarTerm v c m++polarPoly ps v) x=0 ∧ quad (polarTerm v c m++polarPoly ps v) x=_
    rw [TernaryCoerciveCells.leading_append,quad_append,ih.1,ih.2]
    cases m <;> simp [polarTerm,form,quad,polar,tri,atom,monH,monQ,castPoint,castQ] <;> ring

private theorem polar_low (f : Objective 4) (v : Point 4) : IsQuadratic (polarPoly f v) := by
  intro t ht; obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp ht
  cases h : p.2 <;> simp [polarTerm,h] at hm
  rcases hm with h|h|h <;> subst t <;> trivial

private theorem polar_eval (f : Objective 4) (v x : Point 4) :
    (evaluate (polarPoly f v) x:ℝ)=polar f castQ (castPoint x) (castPoint v) := by
  induction f with
  | nil => simp [polarPoly,evaluate,polar,tri]
  | cons p ps ih =>
    obtain ⟨c,m⟩ := p
    change (evaluate (polarTerm v c m++polarPoly ps v) x:ℝ)=_
    rw [eval_append,Rat.cast_add,ih]
    cases m <;> simp [polarTerm,evaluate,Monomial.eval,polar,tri,atom,castPoint,castQ] <;> ring

def raySign (f : Objective 4) (v : Point 4) := rayCheck f v && nonnegative (polarPoly f v) (orthant 4)

theorem ray_sound (f : Objective 4) (v : Point 4) (ok : raySign f v=true)
    (finite : boundary f≠.unbounded) : copositive f := by
  simp only [raySign,Bool.and_eq_true] at ok
  obtain ⟨r,q⟩ := ok
  obtain ⟨nn,nz,sg⟩ := (ray_iff ..).1 r
  obtain ⟨j,hj⟩ := nz
  have pos (u : Space 3) (un : ∀ i,0≤u i) : 0≤polar f castQ u (castPoint v) := by
    by_contra! neg
    have spec := polar_spec f v u
    obtain ⟨x,hx,lt⟩ := CubicNegativeSecondOrder.unbounded _ un spec.1 (spec.2.trans_lt neg) 0
    exact (not_lt_of_ge ((nonnegative_spec _ _ (polar_low f v)).1 q x ((orthant_spec ..).2 hx))) lt
  by_contra bad
  have neg : ¬∀ u : Space 3,(∀ i,0≤u i) → 0≤cubic f castQ u := by
    intro hp; apply bad; intro x hx; rw [CubicBoundaryEscape.same_form]; exact hp x hx
  obtain ⟨u,hu,lt⟩ := support_negative f (castPoint v) (fun i => by change (0:ℝ)≤v i; exact_mod_cast nn i)
    ⟨j,by change (0:ℝ)<v j; exact_mod_cast hj⟩ sg (fun u hu _ => pos u hu.2.1) neg
  exact (not_lt_of_ge (finite_faces f finite u hu)) lt

theorem ray_complete (f : Objective 4) (v : Point 4) (nn : nonneg v) (nz : ∃ i,0<v i)
    (sg : singular f (castPoint v)) (hc : copositive f) : raySign f v=true := by
  simp only [raySign,Bool.and_eq_true]
  refine ⟨(ray_iff ..).2 ⟨nn,nz,sg⟩,(nonnegative_spec _ _ (polar_low f v)).2 ?_⟩
  intro x hx; have xn := (orthant_spec ..).1 hx
  apply (Rat.cast_nonneg (K:=ℝ)).mp
  rw [polar_eval]
  let u := castPoint x; let d := castPoint v
  by_contra! neg
  let t := (1+|cubic f castQ u|)/(-polar f castQ u d)
  have hp : 0< -polar f castQ u d := neg_pos.mpr neg
  have tp : 0<t := div_pos (by linarith [abs_nonneg (cubic f castQ u)]) hp
  have big := (div_mul_cancel₀ (1+|cubic f castQ u|) hp.ne')
  change t*(-polar f castQ u d)=_ at big
  have H := hc (fun i => u i+t*d i) (fun i => add_nonneg (by change (0:ℝ)≤x i; exact_mod_cast xn i)
    (mul_nonneg tp.le (by change (0:ℝ)≤v i; exact_mod_cast nn i)))
  rw [CubicBoundaryEscape.same_form,expansion,sg u,value_at_singular f d sg] at H
  linarith only [H,big,le_abs_self (cubic f castQ u)]

/-- Simpson's three-point identity is exact for a cubic directional increment. -/
theorem integrated_polar (f : Objective (n+1)) (x v : Space n) (t : ℝ) :
    6*(cubic f castQ (x+t • v)-cubic f castQ x)=t*(polar f castQ x v+
      4*polar f castQ (x+(t/2) • v) v+polar f castQ (x+t • v) v) := by
  unfold cubic polar
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (u w z : Space n) : tri (p::ps) castQ u w z=(p.1:ℝ)*atom u w z p.2+tri ps castQ u w z := rfl
    simp only [cons]
    cases p.2 <;> simp only [atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih

def monotoneSign (f : Objective 4) (v : Point 4) :=
  decide (∃ i,0<v i) && nonnegative (polarPoly f v) (orthant 4)

theorem monotone_complete (f : Objective 4) (v : Point 4) (nz : ∃ i,0<v i)
    (mon : ∀ x : Space 3,(∀ i,0≤x i) → 0≤polar f castQ x (castPoint v)) :
    monotoneSign f v=true := by
  simp only [monotoneSign,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨nz,(nonnegative_spec _ _ (polar_low f v)).2 ?_⟩
  intro x hx
  have non := (orthant_spec x).mp hx
  have bound := mon (castPoint x) (fun i => by change 0≤(x i:ℝ); exact_mod_cast non i)
  rw [←polar_eval] at bound; exact_mod_cast bound

theorem monotone_sound (f : Objective 4) (v : Point 4) (ok : monotoneSign f v=true)
    (finite : boundary f≠.unbounded) : copositive f := by
  simp only [monotoneSign,Bool.and_eq_true] at ok
  obtain ⟨nz,q⟩ := ok
  have pos (x : Space 3) (nn : ∀ i,0≤x i) : 0≤polar f castQ x (castPoint v) := by
    by_contra! neg
    have parts := polar_spec f v x
    obtain ⟨w,hw,lt⟩ := CubicNegativeSecondOrder.unbounded _ nn parts.1 (parts.2.trans_lt neg) 0
    exact (not_lt_of_ge ((nonnegative_spec _ _ (polar_low f v)).1 q w ((orthant_spec ..).2 hw))) lt
  intro x hx
  let u := castPoint v
  let S := Finset.univ.filter (fun i => 0<u i)
  obtain ⟨i,iv⟩ := of_decide_eq_true nz
  have iu : 0<u i := by change 0<(v i:ℝ); exact_mod_cast iv
  obtain ⟨j,jm,minj⟩ := S.exists_min_image (fun l => x l/u l) ⟨i,by simp [S,iu]⟩
  have uj : 0<u j := (Finset.mem_filter.mp jm).2
  let t := x j/u j
  have tp : 0≤t := div_nonneg (hx j) uj.le
  let y := x-t • u
  have yn (l) : 0≤y l := by
    change 0≤x l-t*u l
    by_cases h : 0<u l
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (minj l (by simp [S,h])))
    · linarith only [hx l,mul_nonpos_of_nonneg_of_nonpos tp (le_of_not_gt h)]
  have yj : y j=0 := by change x j-(x j/u j)*u j=0; rw [div_mul_cancel₀ _ uj.ne',sub_self]
  have cy : 0≤form f y := by
    by_cases zeros : y=0
    · rw [zeros]; have z := form_scale f (0 : Space 3) 0; simp at z; exact z.ge
    let r := ‖y‖
    have rp : 0<r := norm_pos_iff.mpr zeros
    let d := r⁻¹ • y
    have norm : ‖d‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]; exact inv_mul_cancel₀ rp.ne'
    have hu : d∈boundaryUnit 3 := ⟨norm,fun l => mul_nonneg (inv_pos.mpr rp).le (yn l),j,by simp [d,yj]⟩
    have scaled := form_scale f y r⁻¹
    have positive := finite_faces f finite d hu
    change 0≤form f (fun i => r⁻¹*y i) at positive
    rw [scaled] at positive; exact nonneg_of_mul_nonneg_right positive (pow_pos (inv_pos.mpr rp) _)
  have endpt : y+t • u=x := sub_add_cancel _ _
  have midpoint (l) : 0≤(y+(t/2) • u) l := by
    have bound := yn l; change 0≤x l-t*u l at bound
    change 0≤(x l-t*u l)+(t/2)*u l; linarith only [bound,hx l]
  have step := integrated_polar f y u t
  rw [endpt] at step
  rw [CubicBoundaryEscape.same_form] at cy ⊢
  have b := mul_nonneg tp (add_nonneg (add_nonneg (pos y yn) (mul_nonneg (by norm_num : (0:ℝ)≤4) (pos _ midpoint))) (pos x hx))
  linarith only [step,cy,b]

end CubicRegularBoundary

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicRegularBoundary.pencil_spec,
    `CubicRegularBoundary.complete,
    `CubicRegularBoundary.normalize,
    `CubicRegularBoundary.strict_at,
    `CubicRegularBoundary.negative_facet,
    `CubicRegularBoundary.finite_faces,
    `CubicRegularBoundary.boundary_cop,
    `CubicRegularBoundary.ray_iff,
    `CubicRegularBoundary.polar_spec,
    `CubicRegularBoundary.ray_sound,
    `CubicRegularBoundary.ray_complete, `CubicRegularBoundary.integrated_polar,
    `CubicRegularBoundary.monotone_complete, `CubicRegularBoundary.monotone_sound]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
