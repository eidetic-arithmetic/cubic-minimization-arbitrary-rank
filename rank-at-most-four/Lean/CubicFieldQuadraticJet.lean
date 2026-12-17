import CubicFieldAffineOptimizer
import TernaryRationalZero

/-! On the full-span real axis a rational quadratic vanishes exactly when it
is the derivative of the leading norm in a rational translation direction. -/
namespace CubicFieldQuadraticJet
open CubicPolyhedra TernaryLeading TernarySecondOrder TernaryRationalZero TernaryAffineDescent
open CubicFieldAffineOptimizer CubicFieldPerturbation CubicFieldNormChart TernaryUnitDescent
open OneRecessionDirection IntegralUnitPeriod NumberField
open scoped NumberField
abbrev QForm := Fin 6 → ℚ
def indices : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def packed (i j : Fin 3) : Fin 6 := (![![0,1,2],![1,3,4],![2,4,5]] : Fin 3 → Fin 3 → Fin 6) i j
def pair (i j : Fin 3) : QForm := Pi.single (packed i j) 1
def ratVec (u : Weights) : Fin 3 → ℝ := fun i => u i

noncomputable def value (x : Fin 3 → ℝ) : QForm →ₗ[ℚ] ℝ where
  toFun u := ∑ h,(u h:ℝ)*(x (indices h).1*x (indices h).2)
  map_add' u v := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a u := by simp [Algebra.smul_def,Finset.mul_sum,mul_assoc]

theorem pair_value (x : Fin 3 → ℝ) (i j : Fin 3) : value x (pair i j)=x i*x j := by
  change (∑ h,(((Pi.single (packed i j) 1 : QForm) h:ℚ):ℝ)*(x (indices h).1*x (indices h).2))=_
  rw [Finset.sum_eq_single (packed i j)]
  · rw [Pi.single_eq_same,Rat.cast_one,one_mul]
    fin_cases i <;> fin_cases j <;> simp [indices,packed] <;> ring
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

private theorem rat_smul_real (a : ℚ) (v : ℝ) : a • v=(a:ℝ)*v := rfl

def insertion (i j k : Fin 3) : Weights →ₗ[ℚ] QForm where
  toFun u := u i • pair j k
  map_add' u v := by simp [add_smul]
  map_smul' a u := by simp [mul_smul]

def termJet : Monomial 3 → Weights →ₗ[ℚ] QForm
  | .cubic i j k => insertion i j k+insertion j i k+insertion k i j
  | _ => 0

def jet (g : Objective 3) : Weights →ₗ[ℚ] QForm := (g.map fun p => p.1 • termJet p.2).sum

theorem jet_value (g : Objective 3) (x : Fin 3 → ℝ) (u : Weights) :
    value x (jet g u)=derivH g x (ratVec u) := by
  induction g with
  | nil => simp [jet,derivH]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change value x ((c • termJet m+jet ts) u)=(c:ℝ)*jetTerm x (ratVec u) m+derivH ts x (ratVec u)
    rw [LinearMap.add_apply,map_add,ih,LinearMap.smul_apply,map_smul]; congr 1
    cases m <;> simp [termJet,insertion,pair_value,jetTerm,ratVec,rat_smul_real] <;> ring

def complement : Weights →ₗ[ℚ] QForm := ∑ i,insertion i 0 i

theorem complement_value (x : Fin 3 → ℝ) (w : Weights) :
    value x (complement w)=x 0*linearR w x := by
  simp [complement,linearR,Fin.sum_univ_three,insertion,pair_value,rat_smul_real]; ring

def quadraticCoefficients (f : Objective 3) : QForm := (f.map fun t => match t.2 with
  | .quadratic i j => t.1 • pair i j
  | _ => 0).sum

theorem quadratic_value (f : Objective 3) (x : Fin 3 → ℝ) :
    value x (quadraticCoefficients f)=quad f x := by
  induction f with
  | nil => simp [quadraticCoefficients,quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    cases m <;> simp [quadraticCoefficients,quad,monQ,pair_value,rat_smul_real] at ih ⊢ <;> rw [ih]

theorem diagonal_jet (g : Objective 3) (v : Fin 3 → ℝ) : derivH g v v=3*form g v := by
  induction g with
  | nil => simp [derivH,form]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*jetTerm v v m+derivH ts v v=3*((c:ℝ)*monH m v+form ts v)
    rw [ih]; cases m <;> simp [jetTerm,monH] <;> ring

variable {K : Type*} [Field K] [NumberField K]

theorem obs_integral {F : Type*} [Field F] [Algebra ℝ F] (e : Basis (Fin 3) ℤ (𝓞 K)) (φ : K →+* F)
    (z : Point 3) : obs e φ (fun i => (z i:ℝ))=φ ((e.equivFun.symm z:𝓞 K):K) := by
  have h := congrArg (fun a : 𝓞 K => φ (a:K)) (e.sum_repr (e.equivFun.symm z))
  simpa [obs,zsmul_eq_mul,map_sum] using h

theorem no_rational_zero (g : Objective 3) (c : Chart K g) {v : Weights} (hv : v≠0) :
    form g (ratVec v)≠0 := by
  let W := integral v
  let D := denominator v
  have hW : W≠0 := by
    obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by by_contra! hh; exact hv (funext hh)
    exact fun h => integral_ne hi (congrFun h i)
  have hz : c.lattice.mulVec W≠0 := by
    intro he
    have hh := congrArg (fun x => c.lattice.adjugate.mulVec x) he
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hW ((smul_eq_zero.mp hh).resolve_left c.fullRank)
  have helem : ((c.basis.equivFun.symm (c.lattice.mulVec W):𝓞 K):K)≠0 := by
    intro he
    have h0 : c.basis.equivFun.symm (c.lattice.mulVec W)=0 := by exact_mod_cast he
    exact hz (c.basis.equivFun.symm.injective (h0.trans (map_zero _).symm))
  have scaled : (fun i => (W i:ℝ))=(D:ℝ) • ratVec v := by
    funext i
    change (W i:ℝ)=(D:ℝ)*(v i:ℝ)
    rw [mul_comm]; exact_mod_cast integral_eq v i
  have hi : (fun i => ((c.lattice.mulVec W i:ℤ):ℝ))=realImage c.lattice (fun i => (W i:ℝ)) := by
    funext i; simp [realImage,Matrix.mulVec,dotProduct]
  have hn {F : Type} [Field F] [Algebra ℝ F] (φ : K →+* F) :
      obs c.basis φ (realImage c.lattice (ratVec v))≠0 := by
    intro ha
    have hh := obs_integral c.basis φ (c.lattice.mulVec W)
    rw [hi,scaled,real_smul,obs_smul,ha,mul_zero] at hh
    exact ((map_ne_zero φ).2 helem) hh.symm
  rw [c.leading]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast c.scale_pos.ne') (hn (F:=ℝ) c.realPlace))
    (fun h => hn (F:=ℂ) c.complexPlace (Complex.normSq_eq_zero.mp h))

theorem jet_injective (g : Objective 3) (c : Chart K g) : Function.Injective (jet g) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro u hu; by_contra h
  have he := jet_value g (ratVec u) u
  rw [hu,map_zero,diagonal_jet] at he
  exact no_rational_zero g c h (by linarith)

theorem copositive_chart (g : Objective 3) (c : Chart K g) : copositive g := by
  intro x hx; rw [c.leading,real_weights]
  exact mul_nonneg (mul_nonneg (by exact_mod_cast c.scale_pos.le)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (hx j) (c.positive j).le))) (Complex.normSq_nonneg _)

def combined (g : Objective 3) : (Weights × Weights) →ₗ[ℚ] QForm := (jet g).coprod complement

theorem decompose_at (g : Objective 3) (d : Fin 3 → ℝ) (hd : d 0≠0)
    (indep : ∀ w : Weights,linearR w d=0 → w=0)
    (hzero : ∀ u : Weights,value d (jet g u)=0) (injective : Function.Injective (jet g))
    (q : QForm) : ∃ u w,jet g u+complement w=q := by
  have hi : Function.Injective (combined g) := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,w⟩ he
    change jet g u+complement w=0 at he
    have hh := congrArg (value d) he
    rw [map_add,map_zero,hzero,zero_add,complement_value] at hh
    have hw := indep w ((mul_eq_zero.mp hh).resolve_left hd)
    subst w; rw [map_zero,add_zero] at he
    have hu := injective (he.trans (map_zero _).symm)
    exact Prod.ext hu rfl
  have hd : Module.finrank ℚ (Weights × Weights)=Module.finrank ℚ QForm := by
    simp [Weights,QForm,Module.finrank_prod]
  obtain ⟨⟨u,w⟩,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi q
  exact ⟨u,w,he⟩

theorem decompose (g : Objective 3) (c : Chart K g) {d : Fin 3 → ℝ} (E : Expansion g d)
    (hz : form g d=0) (q : QForm) : ∃ u w,jet g u+complement w=q := by
  have hzero u : value d (jet g u)=0 :=
    (jet_value ..).trans (gradient_zero g (copositive_chart g c) E.interior hz (ratVec u))
  exact decompose_at g d (E.interior 0).ne' (full_span E) hzero (jet_injective g c) q

theorem translation_iff (g f : Objective 3) (c : Chart K g) {d : Fin 3 → ℝ}
    (E : Expansion g d) (hz : form g d=0) :
    quad f d=0 ↔ ∃ u : Weights,∀ x,quad f x=derivH g x (ratVec u) := by
  constructor
  · intro h
    obtain ⟨u,w,he⟩ := decompose g c E hz (quadraticCoefficients f)
    have hd := congrArg (value d) he
    rw [map_add,jet_value,gradient_zero g (copositive_chart g c) E.interior hz,zero_add,
      complement_value,quadratic_value,h] at hd
    have hw := full_span E w ((mul_eq_zero.mp hd).resolve_left (E.interior 0).ne')
    subst w; rw [map_zero,add_zero] at he
    exact ⟨u,fun x => (quadratic_value f x).symm.trans ((congrArg (value x) he.symm).trans (jet_value ..))⟩
  · rintro ⟨u,h⟩
    rw [h,gradient_zero g (copositive_chart g c) E.interior hz]

end CubicFieldQuadraticJet
