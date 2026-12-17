import CubicFieldExpansion
import TernaryFieldEscape

/-! A negative linear perturbation on the interior real axis yields a finite
rational certificate of unboundedness. All powers and shifts preserve the
original affine lattice. -/
namespace CubicFieldPerturbation
open NumberField CubicPolyhedra TernarySlices TernaryUnitDescent TernaryAffineDescent
open CubicFieldNormChart CubicFieldExpansion IntegralUnitPeriod CubicFieldUnit
open Filter Topology IntegerLineOptimizer
open scoped NumberField

def coord (j : Fin 3) : Fin 3 → ℝ := fun i => if i=j then 1 else 0

theorem column_image (B : Mat 3) (i j : Fin 3) : realImage B (coord j) i=(B i j:ℝ) := by
  simp [realImage,coord,mul_ite]

theorem pos_columns (M : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ) (hM : Function.Injective M)
    (B : Mat 3) (a : ℝ) (t : ℂ) (d : Fin 3 → ℝ) (w : Weights)
    (hr : 1<a) (hc : ‖t‖<1) (ha : ∀ x,M (realImage B x)=(a*(M x).1,t*(M x).2))
    (hcol : ∀ j,0<(M (coord j)).1) (hs : 0<(M d).1) (hz : (M d).2=0)
    (hp : ∀ i,0<d i) (hw : linearR w d<0) :
    ∃ n : ℕ,(∀ i j,0<(B^n) i j) ∧ ∀ j,0<remainder (B^n) w j := by
  have hp₀ : 0<a⁻¹ := inv_pos.mpr (by linarith)
  have hh (j : Fin 3) := projective_limit M hM (coord j) d a t B hr hc ha hs hz
  have pos (i j : Fin 3) : ∀ᶠ n : ℕ in atTop,0<(B^n) i j := by
    have eq := ((continuous_apply i).tendsto _).comp (hh j)
    have hl : 0<(((M (coord j)).1/(M d).1) • d) i := mul_pos (div_pos (hcol j) hs) (hp i)
    filter_upwards [eq.eventually_const_lt hl] with n hn
    change 0<(a⁻¹)^n*realImage (B^n) (coord j) i at hn
    rw [column_image] at hn
    exact_mod_cast (pos_of_mul_pos_right hn (pow_pos hp₀ n).le)
  have neg (j : Fin 3) : ∀ᶠ n : ℕ in atTop,0<remainder (B^n) w j := by
    have hcon : Continuous (linearR w) := by unfold linearR; fun_prop
    have e₁ := (hcon.tendsto _).comp (hh j)
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le (inv_lt_one_of_one_lt₀ hr)).mul_const (w j:ℝ)
    have e₂ : Tendsto (fun n : ℕ => (a⁻¹)^n*(w j:ℝ)) atTop (𝓝 0) := by simpa using hlim
    have ht : linearR w (((M (coord j)).1/(M d).1) • d)<0 := by
      rw [real_scale]; exact mul_neg_of_pos_of_neg (div_pos (hcol j) hs) hw
    filter_upwards [e₁.eventually_lt e₂ ht] with n hn
    change linearR w ((a⁻¹)^n • realImage (B^n) (coord j)) < (a⁻¹)^n*(w j:ℝ) at hn
    rw [real_scale] at hn
    have hrow := (mul_lt_mul_left (pow_pos hp₀ n)).mp hn
    simp only [linearR,column_image] at hrow
    change 0<w j-∑ i,w i*((B^n) i j:ℚ)
    exact sub_pos.mpr (by exact_mod_cast hrow)
  exact ((Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (pos i))).and
    (Filter.eventually_all.2 neg)).exists

theorem image_matrix (B : Mat 3) (s x : Point 3) : image B s x=B.mulVec x+s := by
  funext i; exact add_comm .. 

theorem iterate_shift (B : Mat 3) (s : Point 3) (n : ℕ) :
    ∃ v : Point 3,∀ x,image (B^n) v x=(image B s)^[n] x := by
  induction n with
  | zero => exact ⟨0,fun x => by simp [image_matrix]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨B.mulVec v+s,fun x => ?_⟩
    rw [Function.iterate_succ_apply',← hv,pow_succ',image_matrix,image_matrix,image_matrix,
      Matrix.mulVec_add,Matrix.mulVec_mulVec]
    abel

abbrev EscapeTrial := Rows × Point 3 × ℚ × Weights × Point 3

def escapes (f : Objective 3) (g : EscapeTrial) : Prop :=
  TernaryFieldEscape.guard f g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2

instance (f : Objective 3) (g : EscapeTrial) : Decidable (escapes f g) := by unfold escapes; infer_instance

variable {K : Type*} [Field K] [NumberField K]

structure Expansion (g : Objective 3) (d : Fin 3 → ℝ) where
  M : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ
  injective : Function.Injective M
  B : Mat 3
  s : Point 3
  a : ℝ
  t : ℂ
  real_expand : 1<a
  complex_contract : ‖t‖<1
  nonzero : t≠0
  transform : ∀ x,M (realImage B x)=(a*(M x).1,t*(M x).2)
  columns_pos : ∀ j,0<(M (coord j)).1
  axis_pos : 0<(M d).1
  axis_zero : (M d).2=0
  interior : ∀ i,0<d i
  preserves : ∀ x,evaluate g (image B s x)=evaluate g x

theorem field_expansion (g : Objective 3) (c : Chart K g)
    (hd : InfinitePlace.mk c.complexPlace≠InfinitePlace.mk (Complex.ofRealHom.comp c.realPlace))
    {d : Fin 3 → ℝ} (hn : ∀ i,0≤d i) (hne : d≠0) (hz : TernaryLeading.form g d≤0) :
    Nonempty (Expansion g d) := by
  let e := c.basis
  let A := c.lattice
  let σ := c.realPlace
  let τ := c.complexPlace
  let M := observations e σ τ A
  obtain ⟨u,J,hr,hc,hu,hU⟩ := on_lattice σ τ hd e A c.fullRank
  let U : Mat 3 := (unitMatrix e u:Mat 3)
  let B := CubicLatticeConjugation.linear A J
  let s := CubicLatticeConjugation.shift A J c.origin
  have hlin : A*B=U*A := by rw [show U=1+A.det • J from hU]; exact CubicLatticeConjugation.commutes A J
  have ha (x : Fin 3 → ℝ) : M (realImage B x)=(σ (u:K)*(M x).1,τ (u:K)*(M x).2) := by
    change (obs e σ (realImage A (realImage B x)),obs e τ (realImage A (realImage B x)))=_
    rw [← CubicLatticeConjugation.real_mult,hlin,CubicLatticeConjugation.real_mult,action,action]; rfl
  have hj (j) : 0<(M (coord j)).1 := by
    change 0<obs e σ (realImage A (coord j)); rw [real_weights]
    simpa [coord,ite_mul] using c.positive j
  have hs : 0<(M d).1 := by
    change 0<obs e σ (realImage A d); rw [real_weights]
    obtain ⟨j,hj⟩ : ∃ j,d j≠0 := by by_contra! hh; exact hne (funext hh)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hn i) (c.positive i).le)
      ⟨j,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hn j) hj.symm) (c.positive j)⟩
  have ht : (M d).2=0 := by
    rw [c.leading] at hz
    apply Complex.normSq_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hz (mul_pos (by exact_mod_cast c.scale_pos) hs)) (Complex.normSq_nonneg _)
  have hi (x : Point 3) : evaluate g (image B s x)=evaluate g x := by
    rw [c.value,c.value,image_matrix]
    change _*Algebra.norm ℚ ((e.equivFun.symm (A.mulVec (B.mulVec x+s)+c.origin):𝓞 K):K)+_=_
    rw [CubicLatticeConjugation.affine_eq,← hU,norm_invariant e u hu]
  exact ⟨⟨M,c.separates,B,s,σ (u:K),τ (u:K),hr,hc,(map_ne_zero τ).2 (NumberField.Units.coe_ne_zero u),
    ha,hj,hs,ht,c.interior d hn hne ht,hi⟩⟩

theorem field_escape (g : Objective 3) (w : Weights) (b : ℚ) (c : Chart K g)
    (hd : InfinitePlace.mk c.complexPlace≠InfinitePlace.mk (Complex.ofRealHom.comp c.realPlace))
    {d : Fin 3 → ℝ} (hn : ∀ i,0≤d i) (hne : d≠0) (hz : TernaryLeading.form g d≤0) (hw : linearR w d<0) :
    ∃ z,escapes (perturbed g w b) z := by
  obtain ⟨E⟩ := field_expansion g c hd hn hne hz
  let B := E.B
  let s := E.s
  obtain ⟨n,hB,hR⟩ := pos_columns E.M E.injective B E.a E.t d w E.real_expand E.complex_contract
    E.transform E.columns_pos E.axis_pos E.axis_zero E.interior hw
  obtain ⟨v,hv⟩ := iterate_shift B s n
  have hi := E.preserves
  have hn' (m : ℕ) (x : Point 3) : evaluate g ((image B s)^[m] x)=evaluate g x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',hi,ih]
  let f := perturbed g w b
  have change' : changes f (B^n) v (RationalProjection.dot w (rational v)) (remainder (B^n) w)=true := by
    apply changes_of_values; intro x
    rw [show f=perturbed g w b from rfl,perturb_value,perturb_value,hv,hn',← hv,affine_change]; ring
  obtain ⟨z,hz'⟩ := TernaryFieldEscape.exists_base change' hB hR
  exact ⟨(B^n,v,_,_,z),hz'⟩

end CubicFieldPerturbation
