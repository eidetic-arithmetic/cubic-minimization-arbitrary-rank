import CubicNormPolyhedron

namespace CubicNormIdentitySamples
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicDenseHeights
open CubicIntegralForms CubicPolyhedra CubicNormPolyhedron IntegerLineOptimizer
open scoped Matrix

/-- The sixty-four evaluations are at fixed integer arguments. -/
def sample (q : Fin 3 → Fin 4) : Vec := fun i => (q i).val
def CubicIn (g : ℤ → ℚ) := ∃ p : RatCubic,∀ k,g k=p.eval k
def InSlots (F : Vec → ℚ) := ∀ (x : Vec) (i : Fin 3),CubicIn (fun k => F (Function.update x i k))

private theorem four {g h : ℤ → ℚ} (pg : CubicIn g) (ph : CubicIn h)
    (same : ∀ j : Fin 4,g j.val=h j.val) : ∀ k,g k=h k := by
  obtain ⟨p,gp⟩ := pg; obtain ⟨q,hq⟩ := ph
  have four (i : Fin 4) : p.eval i.val=q.eval i.val := (gp _).symm.trans ((same i).trans (hq _))
  have h0 := four 0; have h1 := four 1; have h2 := four 2; have h3 := four 3
  change p.eval 3=q.eval 3 at h3
  norm_num [RatCubic.eval] at h0 h1 h2 h3
  have ha : p.a=q.a := by linarith only [h0,h1,h2,h3]
  have hb : p.b=q.b := by linarith only [h0,h1,h2,h3]
  have hc : p.c=q.c := by linarith only [h0,h1,h2,h3]
  intro k; rw [gp,hq]; simp [RatCubic.eval,ha,hb,hc,h0]

theorem exact {F G : Vec → ℚ} (f : InSlots F) (g : InSlots G) :
    (∀ q,F (sample q)=G (sample q)) ↔ ∀ x,F x=G x := by
  refine ⟨fun eq x => ?_,fun eq q => eq _⟩
  have extend (v : Vec) (i : Fin 3) (small : ∀ j : Fin 4,
      F (Function.update v i (j.val:ℤ))=G (Function.update v i (j.val:ℤ))) (k : ℤ) :=
    four (f v i) (g v i) small k
  have u0 (i j : Fin 4) (k : ℤ) : F ![k,i.val,j.val]=G ![k,i.val,j.val] := by
    let v : Vec := ![0,i.val,j.val]
    have upd (b : ℤ) : Function.update v 0 b= ![b,i.val,j.val] := by ext l; fin_cases l <;> simp [v,Function.update]
    rw [←upd]; apply extend; intro b
    have e : sample ![b,i,j] = ![(b.val:ℤ),i.val,j.val] := by ext l; fin_cases l <;> rfl
    rw [upd,←e]; exact eq _
  have u1 (j : Fin 4) (a b : ℤ) : F ![a,b,j.val]=G ![a,b,j.val] := by
    let v : Vec := ![a,0,j.val]
    have upd (c : ℤ) : Function.update v 1 c= ![a,c,j.val] := by ext l; fin_cases l <;> simp [v,Function.update]
    rw [←upd]; apply extend; intro i; rw [upd]; exact u0 i j a
  let v : Vec := ![x 0,x 1,0]
  have upd (c : ℤ) : Function.update v 2 c= ![x 0,x 1,c] := by ext l; fin_cases l <;> simp [v,Function.update]
  have ex : Function.update v 2 (x 2)=x := by rw [upd]; ext i; fin_cases i <;> rfl
  rw [←ex]; apply extend; intro j; rw [upd]; exact u1 j _ _

theorem affine_slots {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ) (d bias : ℚ) :
    InSlots (fun y => d*evaluate f (p+B.mulVec y)+bias) := by
  intro x i
  let base := p+B.mulVec (Function.update x i 0)
  let ray := fun j => B j i
  let q := onLine f base ray
  refine ⟨⟨d*q.a,d*q.b,d*q.c,d*q.d+bias⟩,fun k => ?_⟩
  have setEq : Function.update x i k=Function.update x i 0+k • Pi.single i (1:ℤ) := by
    ext j; by_cases h : j=i <;> simp [h,Function.update,Pi.single_apply]
  have ln : p+B.mulVec (Function.update x i k)=line base ray k := by
    rw [setEq,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one]
    ext j; simp [base,ray,line,Matrix.transpose_apply]; ring
  change d*evaluate f (p+B.mulVec (Function.update x i k))+bias=_
  rw [ln,←restrict_eval]; change d*q.eval k+bias=_
  simp [RatCubic.eval]; ring

def denseObjective (c : Fin 10 → ℤ) : Objective 3 := [
  (c 0,.cubic 0 0 0),(c 1,.cubic 0 0 1),(c 2,.cubic 0 0 2),(c 3,.cubic 0 1 1),
  (c 4,.cubic 0 1 2),(c 5,.cubic 0 2 2),(c 6,.cubic 1 1 1),(c 7,.cubic 1 1 2),
  (c 8,.cubic 1 2 2),(c 9,.cubic 2 2 2)]

theorem dense_value (c : Fin 10 → ℤ) (z : Vec) : evaluate (denseObjective c) z=(evC c z:ℚ) := by
  unfold evC; rw [cubic_eval]; simp [evaluate,denseObjective,Monomial.eval]; ring

theorem norm_slots (a b c : ℤ) (A : Mat) (off : Vec) (gain bias : ℚ) :
    InSlots (fun y => gain*((orderNorm a b c).val (off+A.mulVec y):ℚ)+bias) := by
  let v := denseNorm a b c 1
  have value (z : Vec) : evaluate (denseObjective v) z=((orderNorm a b c).val z:ℚ) := by
    rw [dense_value,denseNorm_eval,Matrix.one_mulVec]
  simpa only [value] using affine_slots (denseObjective v) off A gain bias

def check {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (a b c : ℤ) (A : Mat) (off : Vec) (d gain bias : ℤ) : Bool :=
  decide (∀ q : Fin 3 → Fin 4,
    (d:ℚ)*CubicClearInput.denom f*evaluate f (p+B.mulVec (sample q))=
      (gain:ℚ)*((orderNorm a b c).val (off+A.mulVec (sample q)):ℚ)+bias)

theorem check_iff {n} (f : Objective n) (p : Point n) (B : Matrix (Fin n) (Fin 3) ℤ)
    (a b c : ℤ) (A : Mat) (off : Vec) (d gain bias : ℤ) :
    check f p B a b c A off d gain bias=identityTest f p B a b c A off d gain bias := by
  apply Bool.eq_iff_iff.mpr
  rw [check,decide_eq_true_eq]
  have left := affine_slots f p B ((d:ℚ)*CubicClearInput.denom f) 0
  simp only [add_zero] at left
  rw [exact left (norm_slots a b c A off gain bias)]
  exact ⟨identity_complete f p B a b c A off d gain bias,fun yes => identity_sound f p B a b c A off d gain bias yes⟩

end CubicNormIdentitySamples
