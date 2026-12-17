import CubicBoundaryCertificate
import Mathlib.FieldTheory.PrimitiveElement

namespace CubicIntervalCertificate
open CubicPolyhedra CubicSingularJoins CubicBoundaryGrid CubicBoundaryComparison
open IntegerLineOptimizer TernarySlices RationalPolynomialMesh Polynomial

/-- Reuse the polynomial encoding of the boundary checker. The interval and the
normal quotient allow any primitive element and any polynomial representatives. -/
structure Data where
  data : CubicBoundaryCertificate.Certificate
  left : ℚ
  right : ℚ
  bound : ℕ
  normalQuot : Coeffs
deriving Encodable

def mag (p : Coeffs) (M : ℚ) := p.foldr (fun a r => |a|+M*r) 0
theorem mag_nonneg (p : Coeffs) {M : ℚ} (h : 0≤M) : 0 ≤ mag p M := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg _) (mul_nonneg h ih)

private theorem bounded (p : Coeffs) {M : ℕ} {x : ℝ} (hx : |x|≤M) : |value p x|≤(mag p M:ℝ) := by
  induction p with
  | nil => simp [mag,value,poly]
  | cons a p ih =>
    rw [value_cons]
    change _≤((|a|+(M:ℚ)*mag p M:ℚ):ℝ)
    push_cast
    exact (abs_add_le ..).trans (add_le_add_left (by rw [abs_mul]; exact mul_le_mul hx ih (abs_nonneg _) (Nat.cast_nonneg _)) _)

def error (s : Data) (i : Fin 4) := (s.right-s.left)*mag (coeffDeriv (CubicBoundaryCertificate.coords s.data i)) s.bound
def sample (s : Data) (i : Fin 4) := val (CubicBoundaryCertificate.coords s.data i) s.left

def test (f : Objective 4) (s : Data) := let c := s.data
  decide (c.normal≠0 ∧ s.left<s.right ∧ -(s.bound:ℚ)≤s.left ∧ s.right≤s.bound ∧
    val c.root s.left*val c.root s.right≤0 ∧ ∀ i, error s i<sample s i ∧
      sample s i+error s i≤1 ∧ error s i≤1/(c.resolution:ℚ)) &&
    same (CubicBoundaryCertificate.normalPoly c) (mul c.root s.normalQuot) &&
    (List.finRange 4).all (fun j => same (CubicBoundaryCertificate.gradient f c j) (mul c.root (c.quotient j))) &&
    passes f c.resolution (sample s)

theorem osc (p : Coeffs) (l r : ℚ) (M : ℕ) (bl : -(M:ℚ)≤l) (br : r≤M)
    (t : ℝ) (h : t∈Set.Icc (l:ℝ) r) :
    |value p t-(val p l:ℝ)|≤(((r-l)*mag (coeffDeriv p) M:ℚ):ℝ) := by
  rw [val_cast]; push_cast
  have m : 0≤(mag (coeffDeriv p) M:ℝ) := by exact_mod_cast mag_nonneg _ (Nat.cast_nonneg M)
  by_cases he : (l:ℝ)=t
  · rw [he,sub_self,abs_zero]; exact mul_nonneg (sub_nonneg.mpr h.2) m
  have lt := lt_of_le_of_ne h.1 he
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope (f:=value p) (f':=value (coeffDeriv p)) lt
    (continuous_iff_continuousAt.mpr (fun x => (value_deriv p x).continuousAt)).continuousOn (fun x _ => value_deriv p x)
  have bd := bounded (coeffDeriv p) (M:=M) (x:=z) (abs_le.mpr ⟨(by exact_mod_cast bl : -(M:ℝ)≤l).trans hz.1.le,
    hz.2.le.trans (h.2.trans (by exact_mod_cast br))⟩)
  have e := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq
  rw [←e,abs_mul,abs_of_pos (sub_pos.mpr lt),mul_comm]
  exact mul_le_mul (sub_le_sub_right h.2 _) bd (abs_nonneg _) (sub_nonneg.mpr (h.1.trans h.2))

theorem same_value {p q : Coeffs} (h : same p q=true) (t : ℝ) : value p t=value q t := by
  unfold value; rw [(same_spec ..).1 h]

theorem sound (f : Objective 4) (s : Data) (ok : test f s=true) :
    Correct (evaluate f) nonneg (CubicBoundaryEscape.checked f s.data.normal s.data.resolution) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left] at ok
  obtain ⟨⟨⟨⟨an,lr,bl,br,cross,coord⟩,normal⟩,grad⟩,grid⟩ := ok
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
  apply CubicBoundaryEscape.checked_correct f d (fun i => by rw [abs_of_pos (limits i).1]; exact (limits i).2.1)
    (fun i => (limits i).1) _ _ an _ _ (sample s)
    (fun i => by rw [abs_of_pos (limits i).2.2.1]; exact (limits i).2.2.2)
    (fun i => (close i).trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).2 (coord i).2.2)) grid
  · apply CubicBoundaryCertificate.singular_of_gradient
    intro i; rw [same_value (grad i) t,value_mul,show value s.data.root t=0 from hz,zero_mul]
  · change (∑ i, (s.data.normal i:ℝ)*value (CubicBoundaryCertificate.coords s.data i) t)=0
    rw [←CubicBoundaryCertificate.val_normal,same_value normal t,value_mul,show value s.data.root t=0 from hz,zero_mul]


open Filter Topology
private theorem crossing {p : Coeffs} {t : ℝ} (root : value p t=0) (simple : value (coeffDeriv p) t≠0)
    {P : ℝ × ℝ → Prop} (near : ∀ᶠ z in 𝓝 (t,t),P z) :
    ∃ l r : ℚ,l<r ∧ val p l*val p r≤0 ∧ P (l,r) := by
  obtain ⟨ε,εp,hε⟩ := Metric.eventually_nhds_iff.mp near
  let U := Metric.ball t ε
  have cont : Continuous (value p) := continuous_iff_continuousAt.mpr (fun x => (value_deriv _ x).continuousAt)
  have plus : (U ∩ {x | 0<value p x}).Nonempty := by
    by_contra h
    have loc : IsLocalMax (value p) t := by
      filter_upwards [Metric.ball_mem_nhds t εp] with x hx
      rw [root]; exact le_of_not_gt (fun hh => h ⟨x,hx,hh⟩)
    exact simple (loc.hasDerivAt_eq_zero (value_deriv _ _))
  have minus : (U ∩ {x | value p x<0}).Nonempty := by
    by_contra h
    have loc : IsLocalMin (value p) t := by
      filter_upwards [Metric.ball_mem_nhds t εp] with x hx
      rw [root]; exact le_of_not_gt (fun hh => h ⟨x,hx,hh⟩)
    exact simple (loc.hasDerivAt_eq_zero (value_deriv _ _))
  obtain ⟨a,ha,pa⟩ := Rat.denseRange_cast.exists_mem_open (Metric.isOpen_ball.inter (isOpen_lt continuous_const cont)) plus
  obtain ⟨b,hb,pb⟩ := Rat.denseRange_cast.exists_mem_open (Metric.isOpen_ball.inter (isOpen_lt cont continuous_const)) minus
  change 0<value p a at pa
  change value p b<0 at pb
  have bad : a≠b := by rintro rfl; exact (not_lt_of_ge pa.le) pb
  have va : 0<val p a := by exact_mod_cast (show (0:ℝ)<(val p a:ℝ) by rwa [val_cast])
  have vb : val p b<0 := by exact_mod_cast (show (val p b:ℝ)<0 by rwa [val_cast])
  rcases lt_or_gt_of_ne bad with h|h
  · exact ⟨a,b,h,(mul_neg_of_pos_of_neg va vb).le,hε (by exact max_lt ha hb : dist ((a:ℝ),(b:ℝ)) (t,t)<ε)⟩
  · exact ⟨b,a,h,(mul_neg_of_neg_of_pos vb va).le,hε (by exact max_lt hb ha : dist ((b:ℝ),(a:ℝ)) (t,t)<ε)⟩

theorem bracket (c : CubicBoundaryCertificate.Certificate) (t : ℝ)
    (inside : ∀ i,0<value (CubicBoundaryCertificate.coords c i) t ∧ value (CubicBoundaryCertificate.coords c i) t<1)
    (rt : value c.root t=0) (sd : value (coeffDeriv c.root) t≠0) (N : ℕ) (hn : 0<N) :
    ∃ l r : ℚ,∃ M : ℕ, l<r ∧ -(M:ℚ)≤l ∧ r≤M ∧ val c.root l*val c.root r≤0 ∧
      ∀ i,let p := CubicBoundaryCertificate.coords c i
          let e := (r-l)*mag (coeffDeriv p) M
          e<val p l ∧ val p l+e≤1 ∧ e≤1/(N:ℚ) ∧
          |value p t-(val p l:ℝ)|≤1/(N:ℝ) := by
  obtain ⟨M,big⟩ := exists_nat_gt |t|
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  let F (i) := value (CubicBoundaryCertificate.coords c i)
  let E (i) (z : ℝ × ℝ) := (z.2-z.1)*(mag (coeffDeriv (CubicBoundaryCertificate.coords c i)) M:ℝ)
  have ec (i) : Continuous (E i) := (continuous_snd.sub continuous_fst).mul continuous_const
  have fc (i) : Continuous (fun z : ℝ × ℝ => F i z.1) :=
    (continuous_iff_continuousAt.mpr fun x => (value_deriv _ x).continuousAt).comp continuous_fst
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), -(M:ℝ)<z.1 ∧ z.2<M ∧ ∀ i,
      E i z<F i z.1 ∧ F i z.1+E i z<1 ∧ E i z<1/(N:ℝ) ∧ |F i t-F i z.1|<1/(N:ℝ) := by
    apply Filter.Eventually.and ((isOpen_lt continuous_const continuous_fst).mem_nhds (by exact (abs_lt.mp big).1 : -(M:ℝ)<(t,t).1))
    apply Filter.Eventually.and ((isOpen_lt continuous_snd continuous_const).mem_nhds ((le_abs_self t).trans_lt big))
    apply Filter.eventually_all.mpr
    intro i
    have z : E i (t,t)=0 := by simp [E]
    apply Filter.Eventually.and ((isOpen_lt (ec i) (fc i)).mem_nhds (by simpa [z] using (inside i).1))
    apply Filter.Eventually.and ((isOpen_lt ((fc i).add (ec i)) continuous_const).mem_nhds (by simpa [z] using (inside i).2))
    apply Filter.Eventually.and ((isOpen_lt (ec i) continuous_const).mem_nhds (by change E i (t,t)<_; rw [z]; positivity))
    exact (isOpen_lt (continuous_const.sub (fc i)).abs continuous_const).mem_nhds (by simp; positivity)
  obtain ⟨l,r,lr,sg,h⟩ := crossing rt sd near
  dsimp only at h
  refine ⟨l,r,M,lr,by exact_mod_cast h.1.le,by exact_mod_cast h.2.1.le,sg,fun i => ?_⟩
  obtain ⟨a,b,e,g⟩ := h.2.2 i
  dsimp [E,F] at a b e g
  simp only [←val_cast] at a b g
  exact ⟨by exact_mod_cast a,by exact_mod_cast b.le,by apply (Rat.cast_le (K:=ℝ)).mp; push_cast; exact e.le,g.le⟩


open CubicBoundaryCertificate in
theorem algebraic_complete (f : Objective 4) (d : Space 3) (inside : ∀ i,0<d i ∧ d i<1)
    (sd : singular f d) (positive : ∀ u∈boundaryUnit 3,0<polar f castQ u d)
    (a : Point 4) (an : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0)
    (θ : ℝ) (alg : IsIntegral ℚ θ) (rep : ∀ i,∃ p : ℚ[X],aeval θ p=d i) :
    ∃ s,test f s=true := by
  classical
  obtain ⟨p,hp⟩ := represent (minpoly ℚ θ)
  have coeff (i) : ∃ b : ℚ,∃ tail : Coeffs,value (b::tail) θ=d i := by
    obtain ⟨g,hg⟩ := rep i
    obtain ⟨q,hq⟩ := represent g
    cases q with
    | cons b l => exact ⟨b,l,by simpa only [value,hq,aeval_def] using hg⟩
    | nil =>
      refine ⟨0,[],?_⟩
      have eq : g=0 := hq.symm; rw [eq,map_zero] at hg
      simpa [value,poly] using hg
  choose b tail hb using coeff
  let c : Certificate := ⟨0,a,b,tail,p,fun _ => []⟩
  have vc (i) : value (coords c i) θ=d i := hb i
  have rt : value c.root θ=0 := by change aeval θ (poly p)=0; rw [hp,minpoly.aeval]
  have ds : value (coeffDeriv c.root) θ≠0 := by
    change aeval θ (poly (coeffDeriv p))≠0
    rw [poly_deriv,hp]
    exact (minpoly.irreducible alg).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have quotient (q : Coeffs) (hq : value q θ=0) : ∃ k : Coeffs,same q (mul p k)=true := by
    obtain ⟨k,hk⟩ := minpoly.dvd ℚ θ (p:=poly q) hq
    obtain ⟨l,hl⟩ := represent k
    exact ⟨l,(same_spec ..).2 (by rw [poly_mul,hl,hp,hk])⟩
  obtain ⟨qn,hn⟩ := quotient (normalPoly c) (by rw [val_normal]; simp_rw [vc]; exact ad)
  have gradient_q (i : Fin 4) := quotient (gradient f c i) (by rw [gradient_value]; simp_rw [vc]; apply sd)
  choose qg hg using gradient_q
  have inner (i) : 0<value (coords c i) θ ∧ value (coords c i) θ<1 := vc i ▸ inside i
  have br (N : ℕ) := bracket c θ inner rt ds (max 1 N) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  choose l r M lr bl bu sg bd using br
  let approx : Name 3 := fun N i => val (coords c i) (l N)
  have names : Names approx d := by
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
  have D : Box d := fun i => by rw [abs_of_pos (inside i).1]; exact (inside i).2.le
  obtain ⟨N,ok⟩ := terminates f d D positive approx names
  have npos : 0<N := (of_decide_eq_true ok : 0<N ∧ ∀ g : Grid 3 N,edge g →
    9*TernaryLeading.mass f+1≤(N:ℚ)*polar f castQ (node g) (approx N)).1
  let s : Data := ⟨{c with resolution := N,quotient := qg},l N,r N,M N,qn⟩
  refine ⟨s,?_⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left]
  refine ⟨⟨⟨⟨an,lr N,bl N,bu N,sg N,fun i => ?_⟩,hn⟩,hg⟩,ok⟩
  have vals := bd N i
  simp only [max_eq_right (show 1≤N by omega)] at vals
  exact ⟨vals.1,vals.2.1,vals.2.2.1⟩

def discover (f : Objective 4) (h : ∃ s,test f s=true) :=
  let s := Encodable.choose h
  CubicBoundaryEscape.checked f s.data.normal s.data.resolution

theorem discover_correct (f : Objective 4) (h : ∃ s,test f s=true) :
    Correct (evaluate f) nonneg (discover f h) :=
  sound _ _ (Encodable.choose_spec h)


theorem scale_polar (f : Objective 4) (u d : Space 3) (r : ℝ) :
    polar f castQ (r • u) d=r^2*polar f castQ u d ∧
    polar f castQ u (r • d)=r*polar f castQ u d := by
  induction f with
  | nil => simp [polar,tri]
  | cons p ps ih =>
    have cons (u v w : Space 3) : tri (p::ps) castQ u v w=(p.1:ℝ)*atom u v w p.2+tri ps castQ u v w := rfl
    unfold polar at ih ⊢
    simp only [cons]
    cases e : p.2 <;> simp only [atom,Pi.smul_apply,smul_eq_mul] <;> constructor
    all_goals first | linear_combination ih.1 | linear_combination ih.2

open CubicSurfaceField in
theorem field_complete (f : Objective 4) (d : Space 3) [NumberField (coordField d)]
    (deg : Module.finrank ℚ (coordField d)<4) (hd : ∀ i,0<d i) (sd : singular f d)
    (ord : ∀ u,u∉Submodule.span ℝ {d} → 0<polar f castQ u d) :
    ∃ s,test f s=true := by
  classical
  let F := coordField d
  let emb := (coordField d).val
  have dep : ¬LinearIndependent ℚ (coord d) := by
    intro h; have bad := h.fintype_card_le_finrank; rw [Fintype.card_fin] at bad; omega
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨q,zero,k,hk⟩ := dep
  let a := OneRecessionDirection.integral q
  have an : a≠0 := fun eq => OneRecessionDirection.integral_ne hk (congrFun eq k)
  have za : ∑ i,(a i:ℝ)*d i=0 := by
    have zz := congrArg emb zero
    have h (i) : emb (q i • coord d i)=(q i:ℝ)*d i := by simp [emb,Algebra.smul_def,coord]
    simp only [map_sum,h,map_zero] at zz
    have scal (i) : (a i:ℝ)=(q i:ℝ)*(OneRecessionDirection.denominator q:ℝ) := by
      exact_mod_cast OneRecessionDirection.integral_eq q i
    simp_rw [scal,mul_right_comm (q _:ℝ)]
    rw [←Finset.sum_mul,zz,zero_mul]
  obtain ⟨M,big⟩ := exists_nat_gt (‖d‖+1)
  have mp : (0:ℝ)<M := by linarith [norm_nonneg d]
  let r : ℝ := (M:ℝ)⁻¹
  have rp : 0<r := inv_pos.mpr mp
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ F
  let θ : ℝ := pb.gen
  have alg : IsIntegral ℚ θ := (Algebra.IsIntegral.isIntegral (R:=ℚ) pb.gen).algebraMap (B:=ℝ)
  apply algebraic_complete f (r • d) _ _ _ a an _ θ alg
  · intro i
    obtain ⟨p,hp⟩ := pb.exists_eq_aeval' ((M:F)⁻¹*coord d i)
    refine ⟨p,?_⟩
    change aeval (emb pb.gen) p=(M:ℝ)⁻¹*d i
    rw [aeval_algHom_apply emb pb.gen p,←hp]
    rw [map_mul,map_inv₀,map_natCast]
    rfl
  · intro i
    have up := (le_abs_self (d i)).trans (norm_le_pi_norm d i)
    change 0<r*d i ∧ r*d i<1
    exact ⟨mul_pos rp (hd i),by rw [show r*d i=d i/(M:ℝ) by simp [r,div_eq_inv_mul],div_lt_one mp]; linarith⟩
  · intro v; rw [(scale_polar f d v r).1,sd v,mul_zero]
  · intro u hu
    rw [(scale_polar f u d r).2]
    apply mul_pos rp (ord u ?_)
    intro h
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨one,_,j,hj⟩ := hu
    have z := congrFun hs j
    change s*d j=u j at z
    have sz := (mul_eq_zero.mp (z.trans hj)).resolve_right (hd j).ne'
    simp [sz] at hs
    simp [←hs] at one
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (a _:ℝ) r,←Finset.mul_sum,za,mul_zero]

open CubicSurfaceNodes CubicSurfaceField in
theorem isolated_complete (f : Objective 4) (d : Space 3) (j : Fin 4) (one : d j=1)
    (hd : ∀ i,0<d i) (zero : cubic f castQ d=0) (pos : ∀ᶠ x in 𝓝 d,0≤cubic f castQ x)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (isol : NoSingularPlane f ℂ) :
    ∃ s,test f s=true := by
  obtain ⟨nf,deg,_,_,ord⟩ := isolated_field f j d one zero pos irr isol
  letI := nf
  obtain ⟨S,ds,sg,_⟩ := CubicSurfaceLocus.real_locus f zero pos
  exact field_complete f d (by rcases deg with h|h <;> omega) hd ((sg d).1 ds) ord

end CubicIntervalCertificate

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicIntervalCertificate.mag_nonneg,
    `CubicIntervalCertificate.osc,
    `CubicIntervalCertificate.same_value,
    `CubicIntervalCertificate.sound,
    `CubicIntervalCertificate.bracket,
    `CubicIntervalCertificate.algebraic_complete,
    `CubicIntervalCertificate.discover_correct,
    `CubicIntervalCertificate.scale_polar,
    `CubicIntervalCertificate.field_complete,
    `CubicIntervalCertificate.isolated_complete]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
