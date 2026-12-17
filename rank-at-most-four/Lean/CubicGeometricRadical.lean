import CubicPlanePencils
import CubicBoundedRadical

namespace CubicGeometricRadical
open CubicPolyhedra CubicSingularJoins CubicPlanePencils TernarySlices CubicRadicalKernel
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
def axis (i : Fin n) : Vec n K := fun j => (axisZ i j:ℤ)
private theorem eight_cast (f : Objective n) (a b d : Point n) :
    (CubicBoundedRadical.ratEight (evaluate f) a b d:K)=
      polar f castQ (fun i => (a i:K)+(b i:K)) (fun i => (d i:K))-
      polar f castQ (fun i => (a i:K)) (fun i => (d i:K))-
      polar f castQ (fun i => (b i:K)) (fun i => (d i:K)) := by
  unfold CubicBoundedRadical.ratEight polar
  induction f with
  | nil => simp [evaluate,tri]
  | cons p ps ih =>
    have e (x : Point n) : evaluate (p::ps) x=p.1*p.2.eval x+evaluate ps x := rfl
    have cu (x y z : Vec n K) : tri (p::ps) castQ x y z=(p.1:K)*atom x y z p.2+tri ps castQ x y z := rfl
    simp only [e,cu,Rat.cast_sub,Rat.cast_add,Rat.cast_mul] at ih ⊢
    cases h : p.2 <;> simp [atom,Monomial.eval,Pi.add_apply] <;> linear_combination ih
private theorem linear_polar (f : Objective n) (x u v : Vec n K) (c : K) :
    polar f castQ x (u+v)=polar f castQ x u+polar f castQ x v ∧
    polar f castQ x (c • u)=c*polar f castQ x u := by
  induction f with
  | nil => simp [tri,polar]
  | cons p ps ih =>
    let t (x w : Vec n K) := atom w x x p.2+atom x w x p.2+atom x x w p.2
    have expand (x w : Vec n K) : polar (p::ps) castQ x w=(p.1:K)*t x w+polar ps castQ x w := by
      unfold polar t; simp only [tri,List.map_cons,List.sum_cons,castQ]; ring
    rcases ih with ⟨i,j⟩
    simp only [expand]; cases e : p.2 <;> simp [t,e,atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
      constructor <;> first | linear_combination i | linear_combination j
def directionForm (f : Objective n) (x : Vec n K) : Vec n K →ₗ[K] K where
  toFun := polar f castQ x
  map_add' u v := (linear_polar f x u v 0).1
  map_smul' c u := (linear_polar f x u u c).2
theorem rows (f : Objective n) (v : Vec n K) (i j : Fin n) :
    (∑ k,(row f i j k:K)*v k)=
      polar f castQ (axis i+axis j) v-polar f castQ (axis i) v-polar f castQ (axis j) v := by
  let L : Vec n K →ₗ[K] K := directionForm f (axis i+axis j) - directionForm f (axis i) - directionForm f (axis j)
  have h (k) : (row f i j k:K)=L ((Pi.basisFun K (Fin n)) k) := by
    rw [CubicBoundedRadical.entry,eight_cast]
    have basis : (Pi.basisFun K (Fin n)) k=axis k := by
      ext t; simp [Pi.basisFun_apply,axis,axisZ,Pi.single_apply,eq_comm,apply_ite]
    rw [basis]; rfl
  have sum := congrArg L ((Pi.basisFun K (Fin n)).sum_repr v)
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,←h] at sum
  simpa [mul_comm,L,directionForm] using sum
theorem descend (f : Objective n) (v : Vec n K) (nz : v≠0) (rad : ∀ x,polar f castQ x v=0) :
    ∃ q : Vec n ℚ,q≠0 ∧ InKernel f q := by
  classical
  obtain ⟨k,hk⟩ : ∃ k,v k≠0 := by by_contra! h; exact nz (funext h)
  obtain ⟨l,hl,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem (p:=(⊥ : Submodule ℚ K))
    (x:=v k) (by simpa using hk) inferInstance
  refine ⟨fun j => l (v j),fun he => hl (congrFun he k),fun i j => ?_⟩
  have eq : (∑ s,(row f i j s:K)*v s)=0 := by rw [rows,rad,rad,rad]; ring
  have mult (a : ℚ) (w : K) : l ((a:K)*w)=a*l w := by simpa [Algebra.smul_def] using l.map_smul a w
  have hh := congrArg l eq
  simpa only [map_sum,mult,map_zero,RationalProjection.dot] using hh

attribute [local irreducible] CubicBoundedRadical.find affineData
theorem rank_five_direction {ι : Type*} [Nonempty ι] (P : ι → Submodule K (Vec 5 K))
    (f : Objective 5) (h : ∀ i x,x∈P i → singular f x) (hir : Irreducible (leading f : Poly 5 K))
    (dims : ∀ i,Module.finrank K (P i)=2) (span : (⨆ i,P i)=⊤) :
    ∃ v : Point 5,CubicBoundedRadical.find f=some v ∧ (∃ i,0<v i) ∧ InKernel f (rational v) ∧
      (∀ i,|v i|≤(2:ℤ)^CubicBoundedRadical.lengthBound f) ∧
      ∀ x,evaluate (CubicDifferences.delta f v) x=(affineData f v).val x := by
  obtain ⟨w,nz,r⟩ := rank_five_radical P f h hir dims span
  obtain ⟨q,qn,hq⟩ := descend f w nz r
  have test := CubicBoundedRadical.characterization f
  cases e : CubicBoundedRadical.find f with
  | none => rw [e] at test; exact (qn (test q hq)).elim
  | some v => rw [e] at test; exact ⟨v,rfl,test⟩
theorem no_full_span {ι : Type*} [Nonempty ι] (P : ι → Submodule K (Vec 5 K)) (f : Objective 5)
    (h : ∀ i x,x∈P i → singular f x) (hir : Irreducible (leading f : Poly 5 K))
    (dims : ∀ i,Module.finrank K (P i)=2) (no : CubicBoundedRadical.find f=none) :
    (⨆ i,P i)≠⊤ := by
  intro full
  obtain ⟨v,e,_⟩ := rank_five_direction P f h hir dims full
  rw [no] at e; contradiction
end CubicGeometricRadical

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicGeometricRadical.rows,
    `CubicGeometricRadical.descend,
    `CubicGeometricRadical.rank_five_direction,
    `CubicGeometricRadical.no_full_span]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
