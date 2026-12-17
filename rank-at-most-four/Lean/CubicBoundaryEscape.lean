import CubicBoundaryGrid

namespace CubicBoundaryEscape
open CubicPolyhedra CubicSingularJoins CubicStationaryContact CubicBoundaryComparison CubicBoundaryGrid
open TernaryLeading TernarySlices IntegerLineOptimizer CubicFiberReduction
variable {n : ℕ}

theorem same_form (f : Objective (n+1)) (x : Space n) : form f x=cubic f castQ x := by
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change (p.1:ℝ)*monH p.2 x+form ps x=castQ p.1*atom x x x p.2+cubic ps castQ x
    rw [ih]; cases e : p.2 <;> rfl

theorem support_negative (f : Objective (n+1)) (d : Space n) (hd : ∀ i,0≤d i) (nz : ∃ i,0<d i)
    (sd : singular f d) (pos : ∀ u∈boundaryUnit n,(∃ j,0<d j ∧ u j=0) → 0≤polar f castQ u d)
    (neg : ¬∀ v : Space n,(∀ i,0≤v i) → 0≤cubic f castQ v) :
    ∃ u∈boundaryUnit n,form f u<0 := by
  push_neg at neg
  obtain ⟨x,hx,bad⟩ := neg
  obtain ⟨t,ht,v,hv,⟨j,dj,hj⟩,eq⟩ := split_support x d hx hd nz
  have vn : v≠0 := by
    rintro rfl
    have h : x=(fun i => t*d i) := funext (fun i => by simpa using eq i)
    rw [h,←same_form,form_scale,same_form,value_at_singular f d sd,mul_zero] at bad; exact bad.false
  let r := ‖v‖
  have rp : 0<r := norm_pos_iff.mpr vn
  let u : Space n := r⁻¹ • v
  have un : ‖u‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]; exact inv_mul_cancel₀ rp.ne'
  have ub : u∈boundaryUnit n := ⟨un,fun i => mul_nonneg (inv_pos.mpr rp).le (hv i),j,by simp [u,hj]⟩
  have hpol : polar f castQ v d=r^2*polar f castQ u d := by
    have vru : v=r • u := by simp [u,smul_smul,rp.ne']
    conv_lhs => rw [vru]
    unfold polar
    clear sd bad pos
    induction f with
    | nil => simp [tri]
    | cons p ps ih =>
      have cons (a b c : Space n) : tri (p::ps) castQ a b c=(p.1:ℝ)*atom a b c p.2+tri ps castQ a b c := rfl
      simp only [cons]; cases em : p.2 <;> simp only [atom,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih
  have he : x=(fun i => v i+t*d i) := funext (fun i => (eq i).trans (add_comm ..))
  rw [he,expansion,sd v,value_at_singular f d sd,hpol] at bad
  have nc : cubic f castQ v<0 := by nlinarith only [bad,mul_nonneg ht (mul_nonneg (sq_nonneg r) (pos u ub ⟨j,dj,by simp [u,hj]⟩))]
  refine ⟨u,ub,?_⟩
  change form f (fun i => r⁻¹*v i)<0
  rw [form_scale,same_form]; exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr rp) _) nc

theorem boundary_negative (f : Objective (n+1)) (d : Space n) (hd : ∀ i,0<d i)
    (sd : singular f d) (pos : ∀ u∈boundaryUnit n,0≤polar f castQ u d)
    (neg : ¬∀ v : Space n,(∀ i,0≤v i) → 0≤cubic f castQ v) :
    ∃ u∈boundaryUnit n,form f u<0 := by
  exact support_negative f d (fun i => (hd i).le) ⟨0,hd 0⟩ sd (fun u hu _ => pos u hu) neg

theorem facet_escape (f : Objective (n+1)) {u : Space n} (hu : u∈boundaryUnit n) (bad : form f u<0) :
    Correct (evaluate f) (Covered (faces (fun _ : Fin (n+1) => (1:ℤ)))) .unbounded := by
  obtain ⟨N,nn⟩ := exists_nat_gt ((3*(mass f:ℝ)+1)/(-form f u))
  have M : 0≤(mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have hn : 0<(N:ℝ) := (div_pos (by linarith) (neg_pos.mpr bad)).trans nn
  have hn' : 0<N := by exact_mod_cast hn
  obtain ⟨g,hg,near⟩ := CubicBoundaryGrid.mesh hn' hu
  have b := CubicBoundaryGrid.node_spec hn' g hg
  have cubeOf {z : Space n} (h : z∈boundaryUnit n) : cube z :=
    fun i => ⟨h.2.1 i,(le_abs_self _).trans ((norm_le_pi_norm z i).trans h.1.le)⟩
  have L := (abs_le.mp (form_lip f (cubeOf hu) (cubeOf b) (by positivity) near)).1
  have L' := mul_le_mul_of_nonneg_right L hn.le
  rw [neg_mul,mul_assoc,one_div,inv_mul_cancel₀ hn.ne',mul_one] at L'
  have neg : form f (fun i => (node g i:ℝ))<0 := by
    by_contra! h
    nlinarith only [L',(div_lt_iff₀ (neg_pos.mpr bad)).mp nn,mul_nonneg hn.le h]
  let v := CubicRegularEnds.raw g
  have id (i) : (node g i:ℝ)=CubicRegularEnds.rescale g i := by simp [node,CubicRegularEnds.rescale]
  simp_rw [id] at neg
  have hlead := CubicRegularEnds.grid_value f hn' g
  have hv : lead f v<0 := by
    exact_mod_cast (hlead.trans_lt (mul_neg_of_pos_of_neg (pow_pos hn _) neg))
  obtain ⟨j,hj⟩ := hg.1
  intro H
  obtain ⟨k,hk⟩ := BinaryCoerciveMinimum.descending (onLine f 0 v) (BinaryCoerciveMinimum.clear_negative _ hv) H
  refine ⟨_,(faces_spec ..).2 ⟨TernaryLineDescent.ray_nonneg (y:=0) (fun _ => le_rfl) (v:=v)
    (fun _ => Int.natCast_nonneg _) k,j,?_⟩,(restrict_eval ..) ▸ hk⟩
  simp [CubicPolyhedra.line,v,CubicRegularEnds.raw,hj]

def boundary (f : Objective 4) := onUnion RankThreeMinimum.solve f (faces (fun _ => (1:ℤ)))
def checked (f : Objective 4) (a : Point 4) (N : ℕ) : Answer (Point 4) :=
  match boundary f with
  | .unbounded => .unbounded
  | _ => atGrid f a N
attribute [local irreducible] RankThreeMinimum.solve onUnion atGrid

theorem checked_correct (f : Objective 4) (d : Space 3) (D : Box d) (hd : ∀ i,0<d i)
    (sd : singular f d) (a : Point 4) (an : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0)
    (N : ℕ) (q : Fin 4 → ℚ) (Q : Box (fun i => (q i:ℝ)))
    (near : Near d (fun i => (q i:ℝ)) (1/(N:ℝ))) (ok : passes f N q=true) :
    Correct (evaluate f) nonneg (checked f a N) := by
  have bd := onUnion_correct RankThreeMinimum.solve f (fun A h => RankThreeMinimum.solve_correct _ _ (by omega))
    (faces (fun _ : Fin 4 => (1:ℤ))) (faces_drop _)
  change Correct _ _ (boundary f) at bd
  have escape (h : ¬∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v) :
      Correct (evaluate f) (Covered (faces (fun _ : Fin 4 => (1:ℤ)))) .unbounded := by
    have m := margin_of_pass f D Q near ok
    obtain ⟨u,hu,neg⟩ := boundary_negative f d hd sd (fun z hz => (by positivity : 0≤1/(N:ℝ)).trans (m.2 z hz)) h
    exact facet_escape f hu neg
  unfold checked
  cases he : boundary f with
  | unbounded =>
    rw [he] at bd
    intro H; obtain ⟨x,hx,le⟩ := bd H
    exact ⟨x,((faces_spec ..).1 hx).1,le⟩
  | empty =>
    rw [he] at bd
    refine CubicBoundaryGrid.at_grid_sample f d D hd sd ?_ a an ad N q Q near ok
    apply Classical.byContradiction; intro h
    obtain ⟨x,hx,_⟩ := escape h 0
    exact bd x hx
  | minimum y =>
    rw [he] at bd
    refine CubicBoundaryGrid.at_grid_sample f d D hd sd ?_ a an ad N q Q near ok
    apply Classical.byContradiction; intro h
    obtain ⟨x,hx,le⟩ := escape h (evaluate f y)
    exact (not_lt_of_ge (bd.2 x hx)) le
end CubicBoundaryEscape

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBoundaryEscape.same_form,
    `CubicBoundaryEscape.support_negative,
    `CubicBoundaryEscape.boundary_negative,
    `CubicBoundaryEscape.facet_escape,
    `CubicBoundaryEscape.checked_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
