import CubicIntervalCertificate

namespace CubicSupportedFacet
open CubicPolyhedra CubicSingularJoins CubicBoundaryComparison CubicBoundaryGrid
open TernaryLeading TernarySlices IntegerLineOptimizer CubicFiberReduction CubicBoundaryEscape
open CubicStationaryContact RationalPolynomialMesh Polynomial
abbrev Support := Fin 4 → Bool
def hits (S : Support) {N} (g : Grid 3 N) := ∃ j,S j=true ∧ (g j).val=0
instance (S : Support) {N} (g : Grid 3 N) : Decidable (hits S g) := by unfold hits; infer_instance
def hasSupport (S : Support) (d : Space 3) := ∀ j,S j=true ↔ 0<d j

def gridTest (f : Objective 4) (S : Support) (N : ℕ) (b : Fin 4 → ℚ) :=
  decide (0<N ∧ ∀ g : Grid 3 N,edge g → hits S g → 9*mass f+1≤(N:ℚ)*polar f castQ (node g) b)

private theorem cast_polar (f : Objective 4) (q b : Fin 4 → ℚ) :
    ((polar f castQ q b:ℚ):ℝ)=polar f castQ (fun i => (q i:ℝ)) (fun i => (b i:ℝ)) :=
  CubicSurfaceField.polar_cast (algebraMap ℚ ℝ) f q b

theorem grid_margin (f : Objective 4) {d : Space 3} {S : Support} (support : hasSupport S d) (D : Box d)
    {N : ℕ} {b : Fin 4 → ℚ} (B : Box (fun i => (b i:ℝ)))
    (hd : Near d (fun i => (b i:ℝ)) (1/(N:ℝ))) (ok : gridTest f S N b=true) :
    0<N ∧ ∀ u∈boundaryUnit 3,(∃ j,0<d j ∧ u j=0) → 1/(N:ℝ)≤polar f castQ u d := by
  obtain ⟨hn,test⟩ := of_decide_eq_true ok
  refine ⟨hn,fun u hu ⟨j,dj,uj⟩ => ?_⟩
  obtain ⟨g,hg,zeros,near⟩ := mesh_support hn hu
  have nodeU := node_spec hn g hg
  have V : Box (fun i => (node g i:ℝ)) := fun i => (norm_le_pi_norm _ i).trans nodeU.1.le
  have U : Box u := fun i => (norm_le_pi_norm u i).trans hu.1.le
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have lip := (abs_le.mp (polar_lip f U V D B (by positivity) near hd)).1
  have check : 9*(mass f:ℝ)+1≤(N:ℝ)*((polar f castQ (node g) b:ℚ):ℝ) := by
    exact_mod_cast test g hg ⟨j,(support j).mpr dj,zeros j uj⟩
  rw [cast_polar] at check
  have err := mul_le_mul_of_nonneg_right lip hn'.le
  rw [neg_mul,mul_assoc,one_div,inv_mul_cancel₀ hn'.ne',mul_one] at err
  exact (div_le_iff₀ hn').mpr (by nlinarith only [err,check])

theorem grid_complete (f : Objective 4) (d : Space 3) (S : Support) (sm : hasSupport S d) (D : Box d)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) (b : Name 3) (name : Names b d) :
    ∃ N,gridTest f S N (b N)=true := by
  obtain ⟨c,hc,mar⟩ := support_margin f d ord
  obtain ⟨N,nn⟩ := exists_nat_gt ((18*(mass f:ℝ)+1)/c)
  have M : 0≤(mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have coeff := (div_lt_iff₀ hc).mp nn
  have hN : 0<(N:ℝ) := (div_pos (by linarith) hc).trans nn
  have hn : 0<N := by exact_mod_cast hN
  obtain ⟨B,err⟩ := name N hn
  refine ⟨N,decide_eq_true ⟨hn,fun g hg ⟨j,js,jz⟩ => ?_⟩⟩
  have un := node_spec hn g hg
  let v : Space 3 := fun i => (node g i:ℝ)
  have V : Box v := fun i => (norm_le_pi_norm v i).trans un.1.le
  have same : Near v v (1/(N:ℝ)) := fun i => by simp
  have h := (abs_le.mp (polar_lip f V V D B (by positivity) same err)).2
  have hh := mul_le_mul_of_nonneg_right h hN.le
  rw [mul_assoc,one_div,inv_mul_cancel₀ hN.ne',mul_one] at hh
  have lb := mul_le_mul_of_nonneg_left (mar v un ⟨j,(sm j).mp js,by simp [v,node,jz]⟩) hN.le
  have lower : 9*(mass f:ℝ)+1≤(N:ℝ)*((polar f castQ (node g) (b N):ℚ):ℝ) := by
    rw [cast_polar]; change 9*_+1≤_*polar f castQ v _
    nlinarith only [hh,lb,coeff]
  exact_mod_cast lower

def onSlabs (f : Objective 4) (N : ℕ) :=
  onUnion RankThreeMinimum.solve f (faces (fun _ : Fin 4 => ((⌈radius f N⌉₊+1:ℕ):ℤ)))
def run (f : Objective 4) (N : ℕ) :=
  if boundary f=.unbounded then .unbounded else onSlabs f N

attribute [local irreducible] onUnion RankThreeMinimum.solve

theorem run_correct (f : Objective 4) {d : Space 3} {S : Support} (sm : hasSupport S d) (D : Box d)
    (hd : ∀ j,0≤d j) (nz : ∃ i,0<d i) (face : ∃ j,d j=0) (sd : singular f d)
    {N : ℕ} {b : Fin 4 → ℚ} (B : Box (fun i => (b i:ℝ)))
    (near : Near d (fun i => (b i:ℝ)) (1/(N:ℝ))) (ok : gridTest f S N b=true) :
    Correct (evaluate f) nonneg (run f N) := by
  have bd := onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
    (faces (fun _ : Fin 4 => (1:ℤ))) (faces_drop _)
  change Correct _ _ (boundary f) at bd
  unfold run; split <;> rename_i e
  · rw [e] at bd; intro H; obtain ⟨x,hx,le⟩ := bd H; exact ⟨x,((faces_spec ..).mp hx).1,le⟩
  obtain ⟨hn,margin⟩ := grid_margin f sm D B near ok
  have cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v := by
    by_contra h
    obtain ⟨u,hu,neg⟩ := support_negative f d hd nz sd (fun z hz j => (by positivity : 0≤1/(N:ℝ)).trans (margin z hz j)) h
    have esc := facet_escape f hu neg
    cases eq : boundary f with
    | empty => rw [eq] at bd; obtain ⟨x,hx,_⟩ := esc 0; exact bd x hx
    | minimum y => rw [eq] at bd; obtain ⟨x,hx,lt⟩ := esc (evaluate f y); exact (not_lt_of_ge (bd.2 x hx)) lt
    | unbounded => exact e eq
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have M := mass_nonneg f
  have k : (1:ℝ)≤(K f:ℝ) := by exact_mod_cast (show (1:ℚ)≤K f by unfold K; linarith)
  apply facet_widths f d hd nz face sd cop (K f) (1/(N:ℝ)) k (by positivity) margin (coefficients f D)
  have dn : ‖d‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr D
  rw [max_eq_left dn,mul_one]
  have rn : (radius f N:ℝ)=max 1 (8*(K f:ℝ)/(1/(N:ℝ))) := by simp [radius,div_div_eq_mul_div]
  rw [←rn]; exact_mod_cast Nat.le_ceil (radius f N)

open CubicBoundaryCertificate
abbrev Interval := CubicIntervalCertificate.Data
def restrictTo {R : Type*} [Zero R] (S : Support) (v : Fin 4 → R) (i : Fin 4) :=
  if S i then v i else 0
def masked (S : Support) (s : Certificate) : Certificate :=
  {s with base := restrictTo S s.base, tail := fun i => if S i then s.tail i else []}

theorem masked_value (S : Support) (s : Certificate) (t : ℝ) (i : Fin 4) :
    value (coords (masked S s) i) t=restrictTo S (fun j => value (coords s j) t) i := by
  cases h : S i <;> simp [masked,coords,restrictTo,h,value,poly]

def test (f : Objective 4) (S : Support) (s : Interval) :=
  decide ((∃ i,S i=true) ∧ (∃ j,S j=false) ∧ s.left<s.right ∧ -(s.bound:ℚ)≤s.left ∧
    s.right≤s.bound ∧ val s.data.root s.left*val s.data.root s.right≤0 ∧
    ∀ i,CubicIntervalCertificate.error s i<CubicIntervalCertificate.sample s i ∧
      CubicIntervalCertificate.sample s i+CubicIntervalCertificate.error s i≤1 ∧
      CubicIntervalCertificate.error s i≤1/(s.data.resolution:ℚ)) &&
    (List.finRange 4).all (fun j => same (gradient f (masked S s.data) j) (mul s.data.root (s.data.quotient j))) &&
    gridTest f S s.data.resolution (restrictTo S (CubicIntervalCertificate.sample s))

open CubicIntervalCertificate in
theorem sound (f : Objective 4) (S : Support) (s : Interval) (ok : CubicSupportedFacet.test f S s=true) :
    Correct (evaluate f) nonneg (run f s.data.resolution) := by
  simp only [CubicSupportedFacet.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left] at ok
  obtain ⟨⟨⟨nz,zj,lr,bl,br,cross,coord⟩,grad⟩,grid⟩ := ok
  let p := s.data.root
  have sign : value p s.left*value p s.right≤0 := by rw [←val_cast,←val_cast]; exact_mod_cast cross
  have cont : Continuous (value p) := continuous_iff_continuousAt.mpr (fun x => (value_deriv _ x).continuousAt)
  have le : (s.left:ℝ)≤s.right := by exact_mod_cast lr.le
  obtain ⟨t,ht,hz⟩ : ∃ t∈Set.Icc (s.left:ℝ) s.right,value p t=0 := by
    rcases mul_nonpos_iff.mp sign with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc' le cont.continuousOn (show 0∈Set.Icc _ _ from ⟨r,l⟩)
    · exact intermediate_value_Icc le cont.continuousOn (show 0∈Set.Icc _ _ from ⟨l,r⟩)
  let d : Space 3 := fun i => value (CubicBoundaryCertificate.coords s.data i) t
  have close (i) : |d i-(sample s i:ℝ)|≤(error s i:ℝ) := osc _ _ _ _ bl br t ht
  have limits (i) : 0<d i ∧ d i≤1 ∧ 0<(sample s i:ℝ) ∧ (sample s i:ℝ)≤1 := by
    have a : (error s i:ℝ)<(sample s i:ℝ) := by exact_mod_cast (coord i).1
    have b : (sample s i:ℝ)+(error s i:ℝ)≤1 := by exact_mod_cast (coord i).2.1
    have e := (abs_nonneg _).trans (close i)
    obtain ⟨u,v⟩ := abs_le.mp (close i)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

  let w := restrictTo S d
  have sm : hasSupport S w := by
    intro i; cases h : S i <;> simp [w,restrictTo,h,(limits i).1]
  have h0 (i) : 0≤w i := by cases h : S i <;> simp [w,restrictTo,h,(limits i).1.le]
  have data_eq : (fun i => value (coords (masked S s.data) i) t)=w := funext (masked_value S s.data t)
  have sd : singular f w := by
    rw [←data_eq]; apply singular_of_gradient; intro i
    rw [same_value (grad i) t,value_mul,show value s.data.root t=0 from hz,zero_mul]
  obtain ⟨j,jz⟩ := zj
  apply run_correct f sm _ h0 (nz.imp (fun i => (sm i).mp)) ⟨j,by simp [w,restrictTo,jz]⟩ sd _ _ grid
  · intro i; cases h : S i <;> simp [w,restrictTo,h,abs_of_pos (limits i).1,(limits i).2.1]
  · intro i; cases h : S i <;> simp [restrictTo,h,abs_of_pos (limits i).2.2.1,(limits i).2.2.2]
  · intro i
    cases h : S i
    · simp [w,restrictTo,h]
    · simp only [w,restrictTo,h,if_true]
      exact (close i).trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).2 (coord i).2.2)

open CubicIntervalCertificate in
theorem algebraic_complete (f : Objective 4) (d : Space 3) (S : Support) (sm : hasSupport S d)
    (hd : ∀ i,0≤d i ∧ d i<1) (nz : ∃ i,S i=true) (face : ∃ j,S j=false) (sd : singular f d)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d)
    (θ : ℝ) (alg : IsIntegral ℚ θ) (rep : ∀ i,∃ p : ℚ[X],aeval θ p=d i) :
    ∃ s,CubicSupportedFacet.test f S s=true := by
  classical
  let v (i : Fin 4) := if S i then d i else (1/2:ℝ)
  have dz (i : Fin 4) (h : S i=false) : d i=0 := by
    apply le_antisymm _ (hd i).1
    exact le_of_not_gt (fun p => Bool.noConfusion (h.symm.trans ((sm i).mpr p)))
  have inside (i) : 0<v i ∧ v i<1 := by
    cases h : S i
    · norm_num [v,h]
    · simpa [v,h] using And.intro ((sm i).mp h) (hd i).2
  have repr' (i) : ∃ p : ℚ[X],aeval θ p=v i := by
    cases h : S i
    · exact ⟨C (1/2),by simp [v,h]⟩
    · simpa [v,h] using rep i
  obtain ⟨p,hp⟩ := represent (minpoly ℚ θ)
  have coeff (i) : ∃ b : ℚ,∃ tail : Coeffs,value (b::tail) θ=v i := by
    obtain ⟨g,hg⟩ := repr' i
    obtain ⟨q,hq⟩ := represent g
    cases q with
    | cons b l => exact ⟨b,l,by simpa only [value,hq,aeval_def] using hg⟩
    | nil =>
      refine ⟨0,[],?_⟩
      have eq : g=0 := hq.symm; rw [eq,map_zero] at hg
      simpa [value,poly] using hg
  choose b tail hb using coeff
  let c : Certificate := ⟨0,0,b,tail,p,fun _ => []⟩
  have vc (i) : value (coords c i) θ=v i := hb i
  have rt : value c.root θ=0 := by change aeval θ (poly p)=0; rw [hp,minpoly.aeval]
  have ds : value (coeffDeriv c.root) θ≠0 := by
    change aeval θ (poly (coeffDeriv p))≠0
    rw [poly_deriv,hp]
    exact (minpoly.irreducible alg).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have quotient (q : Coeffs) (hq : value q θ=0) : ∃ k : Coeffs,same q (mul p k)=true := by
    obtain ⟨k,hk⟩ := minpoly.dvd ℚ θ (p:=poly q) hq
    obtain ⟨l,hl⟩ := represent k
    exact ⟨l,(same_spec ..).2 (by rw [poly_mul,hl,hp,hk])⟩

  have actual (i) : value (coords (masked S c) i) θ=d i := by
    rw [masked_value]; cases h : S i <;> simp [restrictTo,h,vc,v,dz]
  have gradient_q (i : Fin 4) := quotient (gradient f (masked S c) i) (by rw [gradient_value]; simp_rw [actual]; apply sd)
  choose qg hg using gradient_q
  have inner (i) : 0<value (coords c i) θ ∧ value (coords c i) θ<1 := vc i ▸ inside i
  have br (N : ℕ) := bracket c θ inner rt ds (max 1 N) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  choose l r M lr bl bu sg bd using br
  let approx : Name 3 := fun N i => val (coords c i) (l N)
  have names : Names approx v := by
    intro N npos
    have close (i) := bd N i
    simp only [max_eq_right (show 1≤N by omega)] at close
    have err (i : Fin 4) : 0≤(r N-l N)*mag (coeffDeriv (coords c i)) (M N) :=
      mul_nonneg (sub_nonneg.mpr (lr N).le) (mag_nonneg _ (Nat.cast_nonneg _))
    constructor
    · intro i
      have pos := (err i).trans_lt (close i).1
      have top : approx N i≤1 := by change val _ _≤1; linarith [(close i).2.1,err i]
      change |(approx N i:ℝ)|≤1
      exact_mod_cast (show |approx N i|≤1 by rw [abs_of_pos pos]; exact top)
    · intro i; rw [←vc i]; exact (close i).2.2.2

  let b' : Name 3 := fun N => restrictTo S (approx N)
  have clipped : Names b' d := by
    intro N hn
    obtain ⟨B,E⟩ := names N hn
    constructor
    · intro i; cases h : S i <;> simp [b',restrictTo,h,B i]
    · intro i; cases h : S i
      · simp [b',restrictTo,h,dz i h]
      · simpa [b',restrictTo,v,h] using E i
  have D : Box d := fun i => by rw [abs_of_nonneg (hd i).1]; exact (hd i).2.le
  obtain ⟨N,ok⟩ := grid_complete f d S sm D ord b' clipped
  have npos : 0<N := (of_decide_eq_true ok).1
  let s : Interval := ⟨{c with resolution := N,quotient := qg},l N,r N,M N,[]⟩
  refine ⟨s,?_⟩
  simp only [CubicSupportedFacet.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left]
  refine ⟨⟨⟨nz,face,lr N,bl N,bu N,sg N,fun i => ?_⟩,hg⟩,ok⟩
  have vals := bd N i
  simp only [max_eq_right (show 1≤N by omega)] at vals
  exact ⟨vals.1,vals.2.1,vals.2.2.1⟩

open CubicSurfaceField in
theorem field_complete (f : Objective 4) (d : Space 3) [NumberField (coordField d)]
    (hd : ∀ i,0≤d i) (nz : ∃ i,0<d i) (face : ∃ j,d j=0) (sd : singular f d)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) :
    ∃ S,∃ s,test f S s=true := by
  classical
  let F := coordField d
  let emb := (coordField d).val
  obtain ⟨M,big⟩ := exists_nat_gt (‖d‖+1)
  have mp : (0:ℝ)<M := by linarith [norm_nonneg d]
  let r : ℝ := (M:ℝ)⁻¹
  have rp : 0<r := inv_pos.mpr mp
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ F
  let θ : ℝ := pb.gen
  have alg : IsIntegral ℚ θ := (Algebra.IsIntegral.isIntegral (R:=ℚ) pb.gen).algebraMap (B:=ℝ)
  let S : Support := fun i => decide (0<d i)
  refine ⟨S,algebraic_complete f (r • d) S ?_ ?_ ?_ ?_ ?_ ?_ θ alg ?_⟩
  · intro i; change decide (0<d i)=true ↔ 0<r*d i
    simp [rp]
  · intro i
    have up := (le_abs_self (d i)).trans (norm_le_pi_norm d i)
    change 0≤r*d i ∧ r*d i<1
    exact ⟨mul_nonneg rp.le (hd i),by rw [show r*d i=d i/(M:ℝ) by simp [r,div_eq_inv_mul],div_lt_one mp]; linarith⟩
  · exact nz.imp (fun _ => decide_eq_true)
  · obtain ⟨j,hj⟩ := face; exact ⟨j,by simp [S,hj]⟩
  · intro v; rw [(CubicIntervalCertificate.scale_polar f d v r).1,sd v,mul_zero]
  · intro u hu; rw [(CubicIntervalCertificate.scale_polar f u d r).2]
    apply mul_pos rp (ord u ?_); intro h; apply hu
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h
    apply Submodule.mem_span_singleton.mpr
    exact ⟨k/r,by rw [smul_smul,div_mul_cancel₀ _ rp.ne',hk]⟩
  · intro i
    obtain ⟨p,hp⟩ := pb.exists_eq_aeval' ((M:F)⁻¹*coord d i)
    refine ⟨p,?_⟩
    change aeval (emb pb.gen) p=(M:ℝ)⁻¹*d i
    rw [aeval_algHom_apply emb pb.gen p,←hp]
    rw [map_mul,map_inv₀,map_natCast]
    rfl

open CubicSurfaceNodes CubicSurfaceField in
theorem isolated_complete (f : Objective 4) (d : Space 3) (j : Fin 4) (one : d j=1)
    (hd : ∀ i,0≤d i) (face : ∃ k,d k=0) (sd : singular f d)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (isol : NoSingularPlane f ℂ) :
    ∃ S,∃ s,test f S s=true := by
  letI := (finite_singular_field f j d one sd irr isol).some
  exact field_complete f d hd ⟨j,by rw [one]; norm_num⟩ face sd ord

abbrev Witness := Support × Interval
def discover (f : Objective 4) (h : ∃ z : Witness,test f z.1 z.2=true) :=
  run f (Encodable.choose h).2.data.resolution

theorem discover_correct (f : Objective 4) (h : ∃ z : Witness,test f z.1 z.2=true) :
    Correct (evaluate f) nonneg (discover f h) :=
  sound _ _ _ (Encodable.choose_spec h)

end CubicSupportedFacet

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSupportedFacet.grid_margin,
    `CubicSupportedFacet.grid_complete,
    `CubicSupportedFacet.run_correct,
    `CubicSupportedFacet.masked_value,
    `CubicSupportedFacet.sound,
    `CubicSupportedFacet.algebraic_complete,
    `CubicSupportedFacet.field_complete,
    `CubicSupportedFacet.isolated_complete,
    `CubicSupportedFacet.discover_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
