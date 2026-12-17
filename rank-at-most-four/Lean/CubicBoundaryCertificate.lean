import CubicBoundaryEscape

namespace CubicBoundaryCertificate
open CubicPolyhedra CubicSingularJoins CubicBoundaryGrid CubicBoundaryComparison
open IntegerLineOptimizer TernarySlices RationalPolynomialMesh
open Polynomial

/-- All polynomials use ascending rational coefficient lists. -/
structure Certificate where
  resolution : ℕ
  normal : Point 4
  base : Fin 4 → ℚ
  tail : Fin 4 → Coeffs
  root : Coeffs
  quotient : Fin 4 → Coeffs
deriving Encodable

def coords (s : Certificate) (i : Fin 4) := s.base i :: s.tail i
private def unit (j i : Fin 4) : Coeffs := if j=i then [1] else []
private def triple (f : Objective 4) (x y z : Fin 4 → Coeffs) := f.foldr (fun p acc =>
  match p.2 with
  | .cubic i j k => add (mul [p.1] (mul (mul (x i) (y j)) (z k))) acc
  | _ => acc) []
def gradient (f : Objective 4) (s : Certificate) (j : Fin 4) :=
  let d := coords s
  add (add (triple f (unit j) d d) (triple f d (unit j) d)) (triple f d d (unit j))
def normalPoly (s : Certificate) :=
  (List.finRange 4).foldr (fun i acc => add (mul [(s.normal i:ℚ)] (coords s i)) acc) []

def valid (f : Objective 4) (s : Certificate) : Bool :=
  decide (s.normal≠0 ∧ val s.root 0≤0 ∧ 0≤val s.root 1 ∧
    ∀ i, mass (s.tail i)<s.base i ∧ s.base i+mass (s.tail i)≤1 ∧
      mass (s.tail i)≤1/(s.resolution:ℚ)) &&
    zero (normalPoly s) &&
    (List.finRange 4).all (fun i => same (gradient f s i) (mul s.root (s.quotient i))) &&
    passes f s.resolution s.base

private theorem val_add (a b : Coeffs) (t : ℝ) : value (add a b) t=value a t+value b t := by
  simp [value,poly_add]
private theorem val_single (a : ℚ) (t : ℝ) : value [a] t=(a:ℝ) := by simp [value,poly]
private theorem val_triple (f : Objective 4) (x y z : Fin 4 → Coeffs) (t : ℝ) :
    value (triple f x y z) t=tri f castQ (fun i => value (x i) t) (fun i => value (y i) t)
      (fun i => value (z i) t) := by
  induction f with
  | nil => simp [triple,value,poly,tri]
  | cons p ps ih =>
    obtain ⟨c,m⟩ := p
    cases m <;> simp only [triple,List.foldr_cons,val_add,value_mul,val_single,tri,List.map_cons,List.sum_cons,atom,
      castQ,mul_zero,zero_add] at ih ⊢ <;> rw [ih]

theorem val_normal (s : Certificate) (t : ℝ) :
    value (normalPoly s) t=∑ i,(s.normal i:ℝ)*value (coords s i) t := by
  have aux (l : List (Fin 4)) : value (l.foldr (fun i acc => add (mul [(s.normal i:ℚ)] (coords s i)) acc) []) t=
      (l.map fun i => (s.normal i:ℝ)*value (coords s i) t).sum := by
    induction l with
    | nil => simp [value,poly]
    | cons i l ih => simp [val_add,value_mul,val_single,ih]
  simpa [normalPoly,←List.ofFn_eq_map,Fin.sum_ofFn,Fin.sum_univ_succ,Function.comp_def] using aux (List.finRange 4)

theorem gradient_value (f : Objective 4) (s : Certificate) (t : ℝ) (j : Fin 4) :
    value (gradient f s j) t=polar f castQ (fun i => value (coords s i) t) (fun i => if j=i then 1 else 0) := by
  simp only [gradient,val_add,val_triple,polar]
  have e : (fun i => value (unit j i) t)=(fun i => if j=i then 1 else 0) := by
    ext i; by_cases h : j=i <;> simp [unit,h,value,poly]
  rw [e]

theorem singular_of_gradient (f : Objective 4) (s : Certificate) (t : ℝ)
    (g : ∀ j,value (gradient f s j) t=0) : singular f (fun i => value (coords s i) t) := by
  let d : Space 3 := fun i => value (coords s i) t
  let L := CubicGeometricRadical.directionForm f d
  have G (j : Fin 4) : L ((Pi.basisFun ℝ (Fin 4)) j)=0 := by
      have e := g j
      simp only [gradient,val_add,val_triple] at e
      have unit_eq : (fun i => value (unit j i) t)=(Pi.basisFun ℝ (Fin 4)) j := by
        ext i; by_cases he : j=i <;> simp [unit,he,Pi.basisFun_apply,Pi.single_apply,eq_comm,value,poly]
      simpa only [L,CubicGeometricRadical.directionForm,gradient,val_add,val_triple,unit_eq,polar,d] using e
  intro v
  change L v=0
  rw [←(Pi.basisFun ℝ (Fin 4)).sum_repr v,map_sum]
  simp only [map_smul,G,smul_zero,Finset.sum_const_zero]

theorem certified_direction (f : Objective 4) (s : Certificate) (h : valid f s=true) :
    ∃ d : Space 3,Box d ∧ (∀ i,0<d i) ∧ singular f d ∧ s.normal≠0 ∧
      (∑ i,(s.normal i:ℝ)*d i)=0 ∧ Box (fun i => (s.base i:ℝ)) ∧
      Near d (fun i => (s.base i:ℝ)) (1/(s.resolution:ℝ)) ∧ passes f s.resolution s.base=true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left] at h
  obtain ⟨⟨⟨⟨an,lo,hi,tails⟩,normal⟩,grad⟩,ok⟩ := h
  have low : value s.root 0≤0 := by
    have h := (val_cast s.root 0).symm
    simp only [Rat.cast_zero] at h; rw [h]; exact_mod_cast lo
  have high : 0≤value s.root 1 := by
    have h := (val_cast s.root 1).symm
    simp only [Rat.cast_one] at h; rw [h]; exact_mod_cast hi
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1)
    ((fun t => (value_deriv s.root t).continuousAt : ∀ t, ContinuousAt (value s.root) t) |> continuous_iff_continuousAt.mpr |>.continuousOn)
    (show 0∈Set.Icc (value s.root 0) (value s.root 1) from ⟨low,high⟩)
  let d : Space 3 := fun i => value (coords s i) t
  have clos (i) : |d i-(s.base i:ℝ)|≤(mass (s.tail i):ℝ) := by
    change |value (s.base i::s.tail i) t-_|≤_
    rw [value_cons,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using bound (s.tail i) ht)
  have coord (i) : 0<d i ∧ d i≤1 ∧ 0<(s.base i:ℝ) ∧ (s.base i:ℝ)≤1 := by
    have a : (mass (s.tail i):ℝ)<(s.base i:ℝ) := by exact_mod_cast (tails i).1
    have b : (s.base i:ℝ)+(mass (s.tail i):ℝ)≤1 := by exact_mod_cast (tails i).2.1
    have m : (0:ℝ)≤(mass (s.tail i):ℝ) := by exact_mod_cast mass_nonneg (s.tail i)
    obtain ⟨l,r⟩ := abs_le.mp (clos i)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨d,fun i => by rw [abs_of_pos (coord i).1]; exact (coord i).2.1,
    fun i => (coord i).1,?_,an,?_,fun i => by rw [abs_of_pos (coord i).2.2.1]; exact (coord i).2.2.2,
    fun i => (clos i).trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).2 (tails i).2.2),ok⟩
  · apply singular_of_gradient
    intro j
    have e := congrArg (fun p : ℚ[X] => p.eval₂ (Rat.castHom ℝ) t) ((same_spec ..).1 (grad j))
    change value (gradient f s j) t=value (mul s.root (s.quotient j)) t at e
    simpa [value_mul,hz] using e
  · rw [←val_normal]
    simp [value,(zero_spec _).1 normal]

def run (f : Objective 4) (s : Certificate) : Option (Answer (Point 4)) :=
  if valid f s then some (CubicBoundaryEscape.checked f s.normal s.resolution) else none
attribute [local irreducible] CubicBoundaryEscape.checked
theorem sound (f : Objective 4) (s : Certificate) {ans : Answer (Point 4)} (h : run f s=some ans) :
    Correct (evaluate f) nonneg ans := by
  unfold run at h
  split at h
  · rename_i yes
    cases h
    obtain ⟨d,D,pos,sd,an,ad,B,near,ok⟩ := certified_direction f s yes
    exact CubicBoundaryEscape.checked_correct f d D pos sd _ an ad _ _ B near ok
  · contradiction

def discover (f : Objective 4) (h : ∃ s,valid f s=true) :=
  let s := Encodable.choose h
  CubicBoundaryEscape.checked f s.normal s.resolution
theorem discover_correct (f : Objective 4) (h : ∃ s,valid f s=true) :
    Correct (evaluate f) nonneg (discover f h) := by
  let s := Encodable.choose h
  exact sound f s (by simp [s,run,Encodable.choose_spec h,discover])


private theorem zero_of_values {p : Coeffs} (h : ∀ t,value p t=0) : poly p=0 := by
  apply Polynomial.funext
  intro q
  have e := h (q:ℝ)
  rw [←val_cast] at e
  have eq : val p q=0 := by exact_mod_cast e
  simpa [Polynomial.eval_zero,←TernarySignProjection.val_at] using eq

/-- A positive rational ordinary singular ray always supplies a finite accepting
certificate after positive rational rescaling into the unit cube. Here the
scaled coordinates are input to the existence theorem only. -/
theorem rational_complete (f : Objective 4) (q : Fin 4 → ℚ) (inside : ∀ i,0<q i ∧ q i≤1)
    (sd : singular f (fun i => (q i:ℝ)))
    (pos : ∀ u∈boundaryUnit 3,0<polar f castQ u (fun i => (q i:ℝ))) :
    ∃ s,valid f s=true := by
  let d : Space 3 := fun i => q i
  have D : Box d := fun i => by
    change |(q i:ℝ)|≤1; rw [abs_of_pos (by exact_mod_cast (inside i).1 : 0<(q i:ℝ))]
    exact_mod_cast (inside i).2
  have name : Names (fun _ => q) d := fun N hn => ⟨D,fun i => by simp [d]⟩
  obtain ⟨N,ok⟩ := terminates f d D pos (fun _ => q) name
  let a : Point 4 := ![(q 1).num*(q 0).den,-((q 0).num*(q 1).den),0,0]
  have a0 : a 0≠0 := by
    change (q 1).num*((q 0).den:ℤ)≠0
    exact mul_ne_zero (Rat.num_ne_zero.mpr (inside 1).1.ne') (by exact_mod_cast (q 0).den_nz)
  have an : a≠0 := fun he => a0 (congrFun he 0)
  have aq : ∑ i,(a i:ℚ)*q i=0 := by
    simp [a,Fin.sum_univ_succ]
    have h0 := Rat.num_div_den (q 0)
    have h1 := Rat.num_div_den (q 1)
    have e0 := (div_eq_iff (by exact_mod_cast (q 0).den_nz : ((q 0).den:ℚ)≠0)).mp h0
    have e1 := (div_eq_iff (by exact_mod_cast (q 1).den_nz : ((q 1).den:ℚ)≠0)).mp h1
    rw [e0,e1]; ring
  let s : Certificate := ⟨N,a,q,fun _ => [],[],fun _ => []⟩
  have vc (t : ℝ) (i) : value (coords s i) t=(q i:ℝ) := val_single (q i) t
  have vn : zero (normalPoly s)=true := (zero_spec _).2 (zero_of_values (fun t => by
    rw [val_normal]; simp_rw [vc]; exact_mod_cast aq))
  have vg (j : Fin 4) : same (gradient f s j) (mul s.root (s.quotient j))=true := by
    apply (same_spec ..).2
    change poly (gradient f s j)=0
    apply zero_of_values
    intro t
    simp only [gradient,val_add,val_triple,vc]
    exact sd (fun i => value (unit j i) t)
  refine ⟨s,?_⟩
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left]
  refine ⟨⟨⟨⟨an,le_rfl,le_rfl,?_⟩,vn⟩,vg⟩,ok⟩
  intro i
  change mass []<q i ∧ q i+mass []≤1 ∧ mass []≤1/(N:ℚ)
  simpa [mass] using (show 0<q i ∧ q i≤1 ∧ 0≤1/(N:ℚ) from ⟨(inside i).1,(inside i).2,by positivity⟩)

end CubicBoundaryCertificate

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBoundaryCertificate.val_normal,
    `CubicBoundaryCertificate.gradient_value,
    `CubicBoundaryCertificate.singular_of_gradient,
    `CubicBoundaryCertificate.certified_direction,
    `CubicBoundaryCertificate.sound,
    `CubicBoundaryCertificate.discover_correct,
    `CubicBoundaryCertificate.rational_complete]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
