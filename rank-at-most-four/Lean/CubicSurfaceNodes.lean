import CubicRationalEnvelope

/-! A linear-algebra proof of the four-point bound for isolated singularities of a
quaternary cubic. All identities are for the input sparse leading form. -/
namespace CubicSurfaceNodes
open CubicPolyhedra CubicSingularJoins
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

def mixed (f : Objective n) (u v w : Vec n K) :=
  tri f castQ u v w + tri f castQ u w v + tri f castQ v u w +
  tri f castQ v w u + tri f castQ w u v + tri f castQ w v u

omit [CharZero K] in
private theorem binary_polar (f : Objective n) (u v w : Vec n K) (a b : K) :
    polar f castQ (a • u+b • v) w =
      a^2*polar f castQ u w+b^2*polar f castQ v w+a*b*mixed f u v w := by
  unfold polar mixed
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (x y z : Vec n K) : tri (p::ps) castQ x y z =
        (p.1:K)*atom x y z p.2 + tri ps castQ x y z := rfl
    simp only [cons]
    cases e : p.2 <;> simp only [atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih

omit [CharZero K] in
theorem scaled (f : Objective n) (u : Vec n K) (hu : singular f u) (t : K) :
    singular f (t • u) := by
  intro w
  simpa [hu w] using binary_polar f u u w t 0

private theorem chord (f : Objective n) {u v : Vec n K} (hu : singular f u) (hv : singular f v)
    (a b : K) : cubic f castQ (a • u + b • v)=0 := by
  let x := a • u
  have h := expansion f castQ x v b
  have sx : singular f x := scaled f u hu a
  change cubic f castQ (x + b • v) = _ at h
  simpa only [sx v,mul_zero,zero_add,add_zero,value_at_singular f x (scaled f u hu a),value_at_singular f v hv,scaled f u hu a v,hv x] using h

/-- Restriction to any three singular vectors, in any ambient dimension. -/
theorem triangle (f : Objective n) (u v w : Vec n K)
    (hu : singular f u) (hv : singular f v) (hw : singular f w) (a b c : K) :
    cubic f castQ (a • u+b • v+c • w) = a*b*c*cubic f castQ (u+v+w) := by
  have formula (A B C : K) :
      cubic f castQ (A • u+B • v+C • w)=A*B*C*mixed f u v w := by
    have h := expansion f castQ (A • u+B • v) w C
    change cubic f castQ (A • u+B • v+C • w)=_ at h
    rw [chord f hu hv,binary_polar,hu w,hv w,hw _,value_at_singular f w hw] at h
    rw [h]; ring
  have unit := formula 1 1 1
  simp only [one_smul,one_mul] at unit
  rw [formula,unit]

/-- Expansion of the polar at a linear combination of three arbitrary vectors. -/
theorem quadratic_expansion (f : Objective n) (u v w z : Vec n K) (a b c : K) :
    polar f castQ (a • u+b • v+c • w) z =
      a^2*polar f castQ u z + b^2*polar f castQ v z + c^2*polar f castQ w z +
      a*b*mixed f u v z + a*c*mixed f u w z + b*c*mixed f v w z := by
  unfold polar mixed
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (x y w : Vec n K) : tri (p::ps) castQ x y w =
        (p.1:K)*atom x y w p.2 + tri ps castQ x y w := rfl
    simp only [cons]
    cases e : p.2 <;> simp only [atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih

/-- In three singular directions the quadratic polar has precisely three cross terms. -/
theorem triangle_polar (f : Objective n) (u v w z : Vec n K)
    (hu : singular f u) (hv : singular f v) (hw : singular f w) (a b c : K) :
    polar f castQ (a • u+b • v+c • w) z =
      a*b*mixed f u v z + a*c*mixed f u w z + b*c*mixed f v w z := by
  have h := quadratic_expansion f u v w z a b c
  simpa only [hu z,hv z,hw z,mul_zero,zero_add] using h

/-- Every plane through three independent singular vectors cuts the surface in a
nonzero scalar multiple of the product of the three plane coordinates. -/
theorem triangle_nonzero (f : Objective 4) (irr : Irreducible (leading f : Poly 4 K))
    (v : Fin 3 → Vec 4 K) (ind : LinearIndependent K v) (sg : ∀ i, singular f (v i)) :
    cubic f castQ (v 0+v 1+v 2) ≠ 0 := by
  intro zero
  have cap := vanishing_codimension f (Submodule.span K (Set.range v)) (fun x hx => by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [Fin.sum_univ_three,triangle f _ _ _ (sg 0) (sg 1) (sg 2),zero,mul_zero]) irr
  rw [finrank_span_eq_card ind,Fintype.card_fin] at cap
  omega

def NoSingularPlane (f : Objective 4) (K : Type*) [Field K] :=
  ∀ S : Submodule K (Vec 4 K), (∀ x ∈ S, singular f x) → Module.finrank K S < 2

/-- Three distinct normalized collinear singular points force the entire joining line
to be singular, because each partial derivative restricts to a binary quadratic. -/
private theorem no_three_relation (f : Objective 4) (isol : NoSingularPlane f K)
    (u v w : Vec 4 K) (hu : singular f u) (hv : singular f v) (hw : singular f w)
    (ind : LinearIndependent K ![u,v]) (a b c : K) (ha : a≠0) (hb : b≠0)
    (rel : a • u + b • v + c • w=0) : False := by
  have e : a • u+b • v=(-c) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left rel
  have hmix (z : Vec 4 K) : mixed f u v z=0 := by
    have p := scaled f w hw (-c) z
    rw [←e,binary_polar,hu z,hv z] at p
    exact (mul_eq_zero.mp (show a*b*mixed f u v z=0 by simpa using p)).resolve_left (mul_ne_zero ha hb)
  let S := Submodule.span K (Set.range ![u,v])
  have cap := isol S (fun x hx z => by
    obtain ⟨r,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    simp [Fin.sum_univ_two,binary_polar,hu z,hv z,hmix z])
  change Module.finrank K (Submodule.span K (Set.range ![u,v])) < 2 at cap
  rw [finrank_span_eq_card ind,Fintype.card_fin] at cap
  omega

private theorem independent_small (f : Objective 4) (irr : Irreducible (leading f : Poly 4 K))
    (isol : NoSingularPlane f K) (j : Fin 4) (k : ℕ) (bound : k ≤ 5)
    (v : Fin k → Vec 4 K) (norm : ∀ i, v i j = 1) (inj : Function.Injective v)
    (sg : ∀ i, singular f (v i)) : LinearIndependent K v := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact linearIndependent_empty_type
    | succ m =>
      have sub {l : ℕ} (e : Fin l ↪ Fin (m+1)) (hl : l < m+1) :
          LinearIndependent K (v ∘ e) :=
        ih l hl (by omega) _ (fun i => norm (e i)) (inj.comp e.injective) (fun i => sg (e i))
      apply Fintype.linearIndependent_iff.mpr
      intro c rel idx
      by_contra hn
      have nz (i) : c i ≠ 0 := by
        intro zero
        have r := rel
        rw [Fin.sum_univ_succAbove _ i,zero,zero_smul,zero_add] at r
        obtain ⟨l,el⟩ := Fin.exists_succAbove_eq (show idx≠i by rintro rfl; exact hn zero)
        exact hn (el ▸ Fintype.linearIndependent_iff.mp (sub (Fin.succAboveEmb i) (by omega))
          (fun k => c (i.succAbove k)) r l)
      have project := congrFun rel j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,norm,mul_one,Pi.zero_apply] at project
      have mb : m≤4 := by omega
      interval_cases m
      · exact nz 0 (by simpa using project)
      · rw [Fin.sum_univ_two] at rel project
        have e : c 1 = -c 0 := by linear_combination project
        rw [e,neg_smul,←sub_eq_add_neg,←smul_sub] at rel
        have bad := inj (sub_eq_zero.mp ((smul_eq_zero.mp rel).resolve_left (nz 0)))
        exact absurd bad (by decide)
      · have h₂ := sub (Fin.castLEEmb (by decide : 2≤3)) (by decide)
        have ind : LinearIndependent K ![v 0,v 1] := by
          convert h₂ using 1
          funext i; fin_cases i <;> rfl
        exact no_three_relation f isol _ _ _ (sg 0) (sg 1) (sg 2) ind (c 0) (c 1) (c 2) (nz 0) (nz 1)
          (by rw [Fin.sum_univ_three] at rel; exact rel)
      · let e := Fin.castLEEmb (by decide : 3≤4)
        have nt := triangle_nonzero f irr (v ∘ e) (sub e (by decide)) (fun i => sg (e i))
        change cubic f castQ (v 0+v 1+v 2) ≠ 0 at nt
        rw [Fin.sum_univ_four] at rel
        have eq : c 0 • v 0+c 1 • v 1+c 2 • v 2=(-c 3) • v 3 := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left rel
        have z := value_at_singular f _ (scaled f (v 3) (sg 3) (-c 3))
        rw [←eq,triangle f _ _ _ (sg 0) (sg 1) (sg 2)] at z
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)) nt) z
      · let e := Fin.castLEEmb (by decide : 3≤5)
        have nt := triangle_nonzero f irr (v ∘ e) (sub e (by decide)) (fun i => sg (e i))
        change cubic f castQ (v 0+v 1+v 2) ≠ 0 at nt
        rw [Fin.sum_univ_succ,Fin.sum_univ_four] at rel
        have eq : c 0 • v 0+c 1 • v 1+c 2 • v 2=(-c 3) • v 3+(-c 4) • v 4 := by
          simp only [neg_smul]; change c 0 • v 0 + (c 1 • v 1+c 2 • v 2+c 3 • v 3+c 4 • v 4)=0 at rel
          apply sub_eq_zero.mp; convert rel using 1
          abel
        have z := chord f (sg 3) (sg 4) (-c 3) (-c 4)
        rw [←eq,triangle f _ _ _ (sg 0) (sg 1) (sg 2)] at z
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)) nt) z

/-- Any finite family of distinct singular points in an affine projective chart is
linearly independent if the surface has no singular projective line. -/
theorem independent {ι : Type*} [Fintype ι] (f : Objective 4)
    (irr : Irreducible (leading f : Poly 4 K)) (isol : NoSingularPlane f K)
    (j : Fin 4) (v : ι → Vec 4 K) (norm : ∀ i,v i j=1)
    (inj : Function.Injective v) (sg : ∀ i,singular f (v i)) : LinearIndependent K v := by
  classical
  have cap : Fintype.card ι ≤ 4 := by
    by_contra! larger
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 5) (β:=ι) (by simp; omega)
    have h := independent_small f irr isol j 5 (by decide) (v ∘ e) (fun i => norm _) (inj.comp e.injective) (fun i => sg _)
    have impossible := h.fintype_card_le_finrank
    simp [Vec] at impossible
  let e := (Fintype.equivFin ι).symm
  exact (linearIndependent_equiv e).mp (independent_small f irr isol j _ (by omega) (v ∘ e)
    (fun i => norm _) (inj.comp e.injective) (fun i => sg _))

end CubicSurfaceNodes

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceNodes.triangle,
    `CubicSurfaceNodes.quadratic_expansion,
    `CubicSurfaceNodes.triangle_polar,
    `CubicSurfaceNodes.triangle_nonzero,
    `CubicSurfaceNodes.independent]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
