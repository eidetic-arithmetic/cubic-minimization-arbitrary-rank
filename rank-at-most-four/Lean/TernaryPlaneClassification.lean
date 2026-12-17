import TernarySquaredPlane
import TernaryConjugateAxes
import ThreeRecessionDirections

/-! A singular direction lying in any rational plane supplies an integer
critical witness. Neither the plane nor a factorization is solver input. -/
namespace TernaryPlaneClassification
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySecondOrder TernarySlices
open TernaryRationalZero TernaryCriticalTail TernaryRationalCones TernaryConjugateAxes
open CubicDifferences TernaryAffineDescent OneRecessionDirection

def combination (u v : Point 3) (s t : ℝ) : Fin 3 → ℝ :=
  fun i => s*castPoint u i+t*castPoint v i

noncomputable def restriction (f : Objective 3) (u v : Point 3) : RatCubic :=
  ⟨H f (rational v), J f (rational v) (rational u),
   J f (rational u) (rational v), H f (rational u)⟩

theorem restriction_eval (f : Objective 3) (u v : Point 3) (s t : ℝ) :
    BinaryCriticalRays.form (restriction f u v) s t = form f (combination u v s t) := by
  have lift (w : Point 3) : (fun i => (Rat.castHom ℝ) (rational w i))=castPoint w := by
    funext i; simp [rational,castPoint]
  have hh (w : Point 3) : ((H f (rational w):ℚ):ℝ)=H f (castPoint w) := by
    simpa only [lift] using mapH (Rat.castHom ℝ) f (rational w)
  have hj (w z : Point 3) : ((J f (rational w) (rational z):ℚ):ℝ)=J f (castPoint w) (castPoint z) := by
    simpa only [lift] using mapJ (Rat.castHom ℝ) f (rational w) (rational z)
  have h := expand f s t 0 (castPoint u) (castPoint v) (0 : Fin 3 → ℝ)
  simp only [zero_smul,add_zero] at h
  rw [← H_real]
  change _=H f (s • castPoint u+t • castPoint v)
  rw [h]
  simp only [BinaryCriticalRays.form,BinaryCriticalRays.cubic,restriction,hh,hj]
  ring

theorem rational_mix (u v : Point 3) (p q : ℚ) (s : ℝ) (hs : 0<s) :
    rationalRay (combination u v (s*p) (s*q)) := by
  let w : Weights := fun i => p*(u i:ℚ)+q*(v i:ℚ)
  have hd : 0<(denominator w:ℝ) := by exact_mod_cast TernaryNormTranslation.denom_pos w
  refine ⟨s/denominator w,integral w,div_pos hs hd,?_⟩
  funext i
  have eq : (integral w i:ℝ)=(p*(u i:ℚ)+q*(v i:ℚ):ℚ)*(denominator w:ℝ) := by
    exact_mod_cast integral_eq w i
  simp only [combination,Pi.smul_apply,smul_eq_mul,castPoint,eq,Rat.cast_add,Rat.cast_mul,
    Rat.cast_intCast]
  field_simp; ring

/-- A nonzero binary restriction has only rational zero rays on this cone. -/
theorem identically_zero (f : Objective 3) (u v : Point 3) {s t : ℝ}
    (hn : ∀ a b : ℝ,0≤a → 0≤b → 0≤form f (combination u v a b))
    (hs : 0≤s) (ht : 0≤t) (hz : form f (combination u v s t)=0)
    (hi : ¬rationalRay (combination u v s t)) (hne : combination u v s t≠0) :
    ∀ a b,form f (combination u v a b)=0 := by
  let p := restriction f u v
  by_cases hp : BinaryCriticalRays.Nonzero p
  · have hc : BinaryCriticalRays.Copositive p := fun a b ha hb =>
      (restriction_eval f u v a b).symm ▸ hn a b ha hb
    obtain ⟨h,h'⟩|⟨a,b,_,k,hk,h₁,h₂⟩ :=
      (BinaryCriticalRays.zero_iff p hp hc hs ht).1 ((restriction_eval f u v s t).trans hz)
    · exact False.elim (hne (by funext i; simp [combination,h,h']))
    · have hkp : 0<k := lt_of_le_of_ne hk (fun he => hne (by funext i; simp [combination,h₁,h₂,← he]))
      exact False.elim (hi (h₁ ▸ h₂ ▸ rational_mix u v a b k hkp))
  · unfold BinaryCriticalRays.Nonzero at hp
    push_neg at hp
    intro a b
    rw [← restriction_eval]
    change BinaryCriticalRays.form p a b=0
    simp [BinaryCriticalRays.form,BinaryCriticalRays.cubic,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]

theorem inward_lift (f : Objective 3) (x : Fin 3 → ℝ) :
    form (liftQ (delta f 1)) x=sumR x*derivH f x 1 := by
  rw [leading_lift]
  have h := shift_quad f 1 x
  rw [shift,quad_append] at h
  change quad f x+quad (delta f 1) x=quad f x+(1:ℕ)*derivH f x 1 at h
  simp only [Nat.cast_one,one_mul] at h
  rw [add_left_cancel h]

theorem witness_on_span (f : Objective 3) (hc : copositive f) {x : Fin 3 → ℝ}
    (hx : adverse f x) {u v : Point 3} (hu : nonneg u) (hu' : u≠0) (hv : nonneg v)
    (hv' : v≠0) (hm : inCone u v x) : ∃ w,critical f w := by
  by_cases hr : rationalRay x
  · exact rational_witness_of_ray f hx hr
  obtain ⟨s,t,hs,ht,rfl⟩ := hm
  let z := combination u v
  have nz : z s t≠0 := TernaryNormOptimizer.nonzero_of_face hx.1
  have pos (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (i) : 0≤z a b i :=
    add_nonneg (mul_nonneg ha (show 0≤(u i:ℝ) by exact_mod_cast hu i)) (mul_nonneg hb (show 0≤(v i:ℝ) by exact_mod_cast hv i))
  have vanish := identically_zero f u v (fun a b ha hb => hc _ (pos a b ha hb)) hs ht hx.2.1 hr nz
  let g := liftQ (delta f 1)
  have support (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : 0≤form g (z a b) := by
    rw [show g=liftQ (delta f 1) from rfl,inward_lift]
    exact mul_nonneg (add_nonneg (add_nonneg (pos a b ha hb 0) (pos a b ha hb 1)) (pos a b ha hb 2))
      (inward_nonneg f hc (pos a b ha hb) (fun _ => zero_le_one) (vanish a b))
  have gz : form g (z s t)=0 := by
    rw [show g=liftQ (delta f 1) from rfl,inward_lift,show derivH f (z s t) 1=0 from hx.2.2.1 1,mul_zero]
  have flat := identically_zero g u v support hs ht gz hr nz
  apply cone_witness f (u:=u) (v:=v) _ hx ⟨s,t,hs,ht,rfl⟩
  refine ⟨hu,hu',hv,hv',fun a b ha hb => ⟨vanish a b,?_⟩⟩
  apply inward_zero f hc (pos a b ha hb) (vanish a b)
  have h := flat a b
  change form (liftQ (delta f 1)) (z a b)=0 at h
  rw [inward_lift] at h
  rcases mul_eq_zero.mp h with h|h
  · have h₀ := pos a b ha hb 0
    have h₁ := pos a b ha hb 1
    have h₂ := pos a b ha hb 2
    change z a b 0+z a b 1+z a b 2=0 at h
    have hz : z a b=0 := by
      funext i; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) i
      · change z a b 0=0; linarith
      · change z a b 1=0; linarith
      · change z a b 2=0; linarith
    change derivH f (z a b) 1=0
    rw [hz]
    clear * - f
    induction f with
    | nil => rfl
    | cons c cs ih =>
      change (c.1:ℝ)*jetTerm 0 1 c.2+derivH cs 0 1=0
      cases c.2 <;> simp [jetTerm,ih]
  · exact h


/-- Isolate the coefficient of the sign which occurs only once in a mixed
ternary row. A permutation preserves the coordinate labels of its rays. -/
theorem oriented {w : Point 3} (hp : ∃ i,0<w i) (hn : ∃ i,w i<0) :
    ∃ (σ : Equiv.Perm (Fin 3)) (e : ℤ), e≠0 ∧ 0<e*w (σ.symm 0) ∧
      e*w (σ.symm 1)≤0 ∧ e*w (σ.symm 2)≤0 := by
  have order (a b c : Fin 3) (h : Function.Injective (![a,b,c] : Fin 3 → Fin 3))
      (e : ℤ) (he : e≠0) (ha : 0<e*w a) (hb : e*w b≤0) (hc : e*w c≤0) :
      ∃ (σ : Equiv.Perm (Fin 3)) (e : ℤ), e≠0 ∧ 0<e*w (σ.symm 0) ∧
        e*w (σ.symm 1)≤0 ∧ e*w (σ.symm 2)≤0 := by
    let τ := Equiv.ofBijective (![a,b,c] : Fin 3 → Fin 3) ((Finite.injective_iff_bijective).mp h)
    exact ⟨τ.symm,e,he,ha,hb,hc⟩
  have h0 : (0<w 0 ∨ 0<w 1 ∨ 0<w 2) ∧ (w 0<0 ∨ w 1<0 ∨ w 2<0) := by
    simpa [Fin.exists_fin_succ] using And.intro hp hn
  by_cases a : w 0>0 ∧ w 1≤0 ∧ w 2≤0
  · exact order 0 1 2 (by decide) 1 (by decide) (by simpa using a.1) (by simpa using a.2.1) (by simpa using a.2.2)
  by_cases b : w 1>0 ∧ w 0≤0 ∧ w 2≤0
  · exact order 1 0 2 (by decide) 1 (by decide) (by simpa using b.1) (by simpa using b.2.1) (by simpa using b.2.2)
  by_cases c : w 2>0 ∧ w 0≤0 ∧ w 1≤0
  · exact order 2 0 1 (by decide) 1 (by decide) (by simpa using c.1) (by simpa using c.2.1) (by simpa using c.2.2)
  by_cases d : w 0<0
  · exact order 0 1 2 (by decide) (-1) (by decide) (by omega) (by omega) (by omega)
  by_cases d' : w 1<0
  · exact order 1 0 2 (by decide) (-1) (by decide) (by omega) (by omega) (by omega)
  exact order 2 0 1 (by decide) (-1) (by decide) (by omega) (by omega) (by omega)

theorem normal_witness (f : Objective 3) (hc : copositive f) {x : Fin 3 → ℝ}
    (hx : adverse f x) (σ : Equiv.Perm (Fin 3)) (p a b : ℕ) (hp : 0<p)
    (hn : TernarySquaredPlane.normal σ p a b x=0) : ∃ v,critical f v := by
  let u := TernarySquaredPlane.first σ p a
  let v := TernarySquaredPlane.second σ p b
  apply witness_on_span f hc hx (u:=u) (v:=v)
  · intro i; obtain ⟨j,rfl⟩ := σ.symm.surjective i
    fin_cases j <;> simp [u,TernarySquaredPlane.first]
  · intro eq; have h := congrFun eq (σ.symm 1); simp [u,TernarySquaredPlane.first] at h; omega
  · intro i; obtain ⟨j,rfl⟩ := σ.symm.surjective i
    fin_cases j <;> simp [v,TernarySquaredPlane.second]
  · intro eq; have h := congrFun eq (σ.symm 2); simp [v,TernarySquaredPlane.second] at h; omega
  · exact TernarySquaredPlane.plane_span σ p a b hp x (fun i => (hx.1.1 i).1) hn

theorem boundary_witness (f : Objective 3) (hc : copositive f) {x : Fin 3 → ℝ}
    (hx : adverse f x) {i : Fin 3} (hi : x i=0) : ∃ v,critical f v := by
  apply normal_witness f hc hx (Equiv.swap i 0) 1 0 0 (by decide)
  simp [TernarySquaredPlane.normal,hi]

theorem dependent_witness (f : Objective 3) (hc : copositive f) {x : Fin 3 → ℝ}
    (hx : adverse f x) {q : Weights} (hq : q≠0) (hqx : linearR q x=0) :
    ∃ v,critical f v := by
  by_cases hi : ∃ i,x i=0
  · obtain ⟨i,he⟩ := hi; exact boundary_witness f hc hx he
  have pos (i) : 0<x i := lt_of_le_of_ne (hx.1.1 i).1 (fun h => hi ⟨i,h.symm⟩)
  let w := integral q
  have eq (i) : (w i:ℝ)=(q i:ℝ)*(denominator q:ℝ) := by exact_mod_cast integral_eq q i
  have hsum : ∑ i,(w i:ℝ)*x i=0 := by
    simp_rw [eq,mul_right_comm (q _:ℝ) (denominator q:ℝ),← Finset.sum_mul]
    change linearR q x*_=0
    rw [hqx,zero_mul]
  have nz : w≠0 := by
    intro he; apply hq; funext i
    have hh := eq i; rw [he] at hh
    have hd : (denominator q:ℝ)≠0 := by exact_mod_cast (TernaryNormTranslation.denom_pos q).ne'
    simp only [Pi.zero_apply,Int.cast_zero] at hh
    exact_mod_cast (mul_eq_zero.mp hh.symm).resolve_right hd
  have signs (k : Point 3) (hk : k≠0) (h : ∑ i,(k i:ℝ)*x i=0) : ∃ i,0<k i := by
    by_contra! hn
    apply hk; funext i; apply le_antisymm (hn i)
    by_contra! hneg
    have strict : (k i:ℝ)*x i<0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) (pos i)
    have allneg (j : Fin 3) : (k j:ℝ)*x j≤0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn j) (pos j).le
    exact (ne_of_lt (Finset.sum_neg' (fun j _ => allneg j) ⟨i,Finset.mem_univ _,strict⟩)) h
  obtain ⟨j,hj⟩ := signs (-w) (neg_ne_zero.mpr nz) (by simpa [neg_mul] using congrArg Neg.neg hsum)
  obtain ⟨σ,e,_,ep,ea,eb⟩ := oriented (signs w nz hsum) ⟨j,by simpa using hj⟩
  let p := e*w (σ.symm 0)
  let a := -(e*w (σ.symm 1))
  let b := -(e*w (σ.symm 2))
  have ha : 0≤a := neg_nonneg.mpr ea
  have hb : 0≤b := neg_nonneg.mpr eb
  apply normal_witness f hc hx σ p.toNat a.toNat b.toNat (by omega)
  have hr := σ.symm.sum_comp (fun i => (w i:ℝ)*x i)
  rw [hsum,Fin.sum_univ_three] at hr
  have cp : (p.toNat:ℝ)=(p:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ep.le
  have ca : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  have cb : (b.toNat:ℝ)=(b:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb
  simp only [TernarySquaredPlane.normal,cp,ca,cb,p,a,b,Int.cast_mul,Int.cast_neg]
  linear_combination (e:ℝ)*hr

end TernaryPlaneClassification
