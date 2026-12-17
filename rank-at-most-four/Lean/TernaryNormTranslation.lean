import CubicFieldQuadraticJet

/-! Rational translations of a homogeneous norm. Clearing its denominator
rescales the full lattice and the field norm by the exact cubic factor. -/
namespace TernaryNormTranslation
open CubicPolyhedra TernaryLeading TernarySecondOrder TernaryRationalZero TernaryAffineDescent
open CubicFieldQuadraticJet CubicFieldNormChart CubicFieldAffineOptimizer TernaryUnitDescent
open OneRecessionDirection CubicOrthantReduction TernaryCoerciveCells NumberField
open scoped NumberField

def translateTerm (c : ℚ) (v : Weights) : Monomial 3 → Objective 3
  | .cubic i j k => [(c,.cubic i j k),(c*v i,.quadratic j k),(c*v j,.quadratic i k),(c*v k,.quadratic i j),
       (c*v i*v j,.linear k),(c*v i*v k,.linear j),(c*v j*v k,.linear i),(c*v i*v j*v k,.constant)]
  | _ => []

def translate (g : Objective 3) (v : Weights) : Objective 3 := g.flatMap fun m => translateTerm m.1 v m.2

theorem quad_append (g f : Objective 3) (x : Fin 3 → ℝ) : quad (g++f) x=quad g x+quad f x := by simp [quad]

theorem translation (g : Objective 3) (v : Weights) :
    (∀ x,form (translate g v) x=form g x) ∧
    (∀ x,quad (translate g v) x=derivH g x (ratVec v)) ∧
    ∀ x : Point 3,(evaluate (translate g v) x:ℝ)=form g (castPoint x+ratVec v) := by
  induction g with
  | nil => simp [translate,quad,form,derivH,evaluate]
  | cons m g ih =>
    obtain ⟨c,m⟩ := m
    have h : translate ((c,m)::g) v=translateTerm c v m++translate g v := rfl
    constructor
    · intro x; rw [h,leading_append,ih.1]
      cases m <;> simp [translateTerm,form,monH]
    constructor
    · intro x; rw [h,quad_append,ih.2.1]
      cases m <;> simp [translateTerm,quad,monQ,derivH,jetTerm,ratVec] <;> ring
    · intro x; rw [h,eval_append,Rat.cast_add,ih.2.2]
      cases m <;> simp [translateTerm,evaluate,Monomial.eval,form,monH,ratVec,castPoint] <;> ring

def linearCoeffs (f : Objective 3) : Weights := fun i => (f.map fun p => match p.2 with
  | .linear j => if i=j then p.1 else 0
  | _ => 0).sum

theorem decomposition (f : Objective 3) (x : Point 3) : (evaluate f x:ℝ)=form f (castPoint x)+
    quad f (castPoint x)+linearR (linearCoeffs f) (castPoint x)+(evaluate f 0:ℝ) := by
  induction f with
  | nil => simp [evaluate,form,quad,linearR,linearCoeffs]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change ((c*m.eval x+evaluate ts x:ℚ):ℝ)=
      (c*monH m (castPoint x)+form ts (castPoint x))+
      (c*monQ m (castPoint x)+quad ts (castPoint x))+_+((c*m.eval 0+evaluate ts 0:ℚ):ℝ)
    have sole (j : Fin 3) : (∑ i,((if i=j then c else 0:ℚ):ℝ)*(x i:ℝ))=(c:ℝ)*(x j:ℝ) := by
      rw [Finset.sum_eq_single j] <;> simp_all
    cases m <;> simp [Monomial.eval,monH,monQ,linearR,linearCoeffs,castPoint,add_mul,sole,
      ite_mul,Finset.sum_add_distrib,ih] at * <;> ring

theorem affine_remainder (f g : Objective 3) (hc : ∀ x,form f x=form g x)
    (hq : ∀ x,quad f x=quad g x) :
    ∃ w : Weights,∃ b : ℚ,∀ x,evaluate f x=evaluate (perturbed g w b) x := by
  refine ⟨linearCoeffs f-linearCoeffs g,evaluate f 0-evaluate g 0,fun x => ?_⟩
  rw [perturb_value]
  apply (show Function.Injective (fun q : ℚ => (q:ℝ)) from Rat.cast_injective)
  push_cast; rw [decomposition f x,decomposition g x,hc,hq]
  simp [RationalProjection.dot,linearR,rational,castPoint,sub_mul,Finset.sum_sub_distrib]; ring

def homogeneous (f : Objective 3) : Objective 3 := f.filter fun t => match t.2 with
  | .cubic .. => true
  | _ => false

theorem homogeneous_spec (f : Objective 3) :
    (∀ x,form (homogeneous f) x=form f x) ∧ ∀ x : Point 3,(evaluate (homogeneous f) x:ℝ)=form f (castPoint x) := by
  induction f with
  | nil => simp [homogeneous,form,evaluate]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    cases m <;> constructor <;> intro x <;>
      simp [homogeneous,evaluate,Monomial.eval,form,monH,castPoint] at ih ⊢ <;> first | rw [ih.1 x] | rw [ih.2 x] | rfl

variable {K : Type*} [Field K] [NumberField K]

structure Origin (K : Type*) [Field K] [NumberField K] (f : Objective 3) extends Chart K (homogeneous f) where
  centered : origin=0
  pure : constant=0
  distinct : InfinitePlace.mk complexPlace≠InfinitePlace.mk (Complex.ofRealHom.comp realPlace)

theorem denom_pos (w : Weights) : 0<denominator w := Finset.prod_pos (fun i _ => (w i).den_pos)

theorem real_dilate (D : ℕ) (A : IntegralUnitPeriod.Mat 3) (x : Fin 3 → ℝ) :
    realImage ((D:ℤ) • A) x=(D:ℝ) • realImage A x := by
  funext i; simp [realImage,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

noncomputable def shiftedChart (f : Objective 3) (v : Weights) (c : Origin K f) : Chart K (translate f v) := by
  let D := denominator v
  let A := c.lattice
  let W := integral v
  have hD : 0<D := denom_pos v
  have hq : (0:ℚ)<D := by exact_mod_cast hD
  have hR : (0:ℝ)<D := by exact_mod_cast hD
  have hr (x : Point 3) : castPoint ((D:ℤ) • x+W)=(D:ℝ) • (castPoint x+ratVec v) := by
    funext i
    change (((D:ℤ)*x i+W i:ℤ):ℝ)=(D:ℝ)*((x i:ℝ)+(v i:ℝ))
    have he : (W i:ℝ)=(v i:ℝ)*(D:ℝ) := by exact_mod_cast integral_eq v i
    push_cast; rw [he]; ring
  refine { c.toChart with
    lattice := (D:ℤ) • A
    fullRank := ?_
    origin := A.mulVec W
    scale := c.scale/(D:ℚ)^3
    scale_pos := div_pos c.scale_pos (pow_pos hq _)
    constant := 0
    value := ?_
    leading := ?_
    separates := ?_
    positive := ?_
    interior := ?_ }
  · rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hD.ne')) c.fullRank
  · intro x
    let z := (D:ℤ) • x+W
    have he := c.value z
    rw [c.centered,c.pure,add_zero,add_zero] at he
    have hmat : ((D:ℤ) • A).mulVec x+A.mulVec W=A.mulVec z := by
      rw [Matrix.smul_mulVec_assoc,show z=(D:ℤ) • x+W from rfl,Matrix.mulVec_add,Matrix.mulVec_smul]
    rw [hmat,add_zero]
    apply (show Function.Injective (fun q : ℚ => (q:ℝ)) from Rat.cast_injective)
    have hz := (homogeneous_spec f).2 z
    rw [show castPoint z=(D:ℝ) • (castPoint x+ratVec v) from hr x] at hz
    have hsc : form f ((D:ℝ) • (castPoint x+ratVec v))=(D:ℝ)^3*form f (castPoint x+ratVec v) :=
      form_scale .. 
    rw [hsc,he] at hz
    dsimp only
    rw [(translation f v).2.2]; push_cast at hz ⊢
    have divide (F S N t : ℝ) (ht : 0<t) (hh : S*N=t^3*F) : F=S/t^3*N := by
      field_simp [ht.ne']; linarith only [hh]
    exact divide _ _ _ _ hR hz
  · intro x; rw [(translation f v).1,← (homogeneous_spec f).1,c.leading,real_dilate,obs_smul,obs_smul]
    simp [Complex.normSq_mul,Complex.normSq_ofReal]; field_simp [ne_of_gt hR]; ring
  · intro x y he
    change (obs c.basis c.realPlace (realImage ((D:ℤ) • A) x),obs c.basis c.complexPlace (realImage ((D:ℤ) • A) x))=_ at he
    simp only [real_dilate,← real_smul] at he
    have h := c.separates he
    exact (smul_right_injective (Fin 3 → ℝ) (ne_of_gt hR)) h
  · intro j
    have he : weight c.basis c.realPlace ((D:ℤ) • A) j=(D:ℝ)*weight c.basis c.realPlace A j := by
      simp [weight,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [he]; exact mul_pos hR (c.positive j)
  · intro x hx hn hz
    rw [real_dilate,obs_smul] at hz
    exact c.interior x hx hn ((mul_eq_zero.mp hz).resolve_left (by simp [ne_of_gt hD]))

end TernaryNormTranslation
