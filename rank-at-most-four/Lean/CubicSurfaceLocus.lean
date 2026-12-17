import CubicRationalEnvelope

/-! Real singular directions of a locally nonnegative leading cubic, computed from its polar. -/
namespace CubicSurfaceLocus
open CubicPolyhedra CubicSingularJoins Filter Topology

variable {n : ℕ} {K : Type*} [Field K]

private theorem polar_pair (f : Objective n) (a b w : Vec n K) (t : K) :
    polar f castQ (a + t • b) w + polar f castQ (a + (-t) • b) w =
      2 * polar f castQ a w + 2*t^2 * polar f castQ b w := by
  unfold polar
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (u v z : Vec n K) : tri (p::ps) castQ u v z =
        (p.1:K)*atom u v z p.2 + tri ps castQ u v z := rfl
    simp only [cons]
    cases e : p.2 <;> simp only [atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih

private theorem polar_smul (f : Objective n) (x w : Vec n K) (t : K) :
    polar f castQ (t • x) w = t^2 * polar f castQ x w := by
  unfold polar
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (u v z : Vec n K) : tri (p::ps) castQ u v z =
        (p.1:K)*atom u v z p.2 + tri ps castQ u v z := rfl
    simp only [cons]
    cases e : p.2 <;> simp [atom,Pi.smul_apply,smul_eq_mul] <;> linear_combination ih

private theorem along (f : Objective n) (d v : Vec n ℝ) (t : ℝ) :
    cubic f castQ (d + t • v) = cubic f castQ d + t*polar f castQ d v +
      t^2*polar f castQ v d + t^3*cubic f castQ v := expansion f castQ d v t

private theorem line_near (d v : Vec n ℝ) {U : Set (Vec n ℝ)} (hd : U ∈ 𝓝 d) :
    ∀ᶠ t : ℝ in 𝓝 0, d + t • v ∈ U := by
  have cont : Continuous (fun t : ℝ => d + t • v) := continuous_const.add (continuous_id.smul continuous_const)
  exact cont.continuousAt.preimage_mem_nhds (by simpa using hd)

private theorem grad_zero (f : Objective n) {d : Vec n ℝ}
    (hz : cubic f castQ d = 0) (pos : ∀ᶠ x in 𝓝 d, 0 ≤ cubic f castQ x) :
    singular f d := by
  intro v
  let p := polar f castQ d v
  let q := polar f castQ v d
  let c := cubic f castQ v
  have min : IsLocalMin (fun t : ℝ => t*p + t^2*q + t^3*c) 0 := by
    filter_upwards [line_near d v pos] with t ht
    change 0 ≤ cubic f castQ (d+t • v) at ht
    simpa [along,hz,p,q,c] using ht
  have der := (((hasDerivAt_id (0:ℝ)).mul_const p).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const q)).add
    (((hasDerivAt_id (0:ℝ)).pow 3).mul_const c)
  simpa using min.hasDerivAt_eq_zero der

/-- At a locally nonnegative zero the reversed polar is positive semidefinite, and its
null vectors are precisely the global real singular vectors of the homogeneous cubic. -/
theorem transverse (f : Objective n) {d : Vec n ℝ}
    (hz : cubic f castQ d = 0) (pos : ∀ᶠ x in 𝓝 d, 0 ≤ cubic f castQ x) (v : Vec n ℝ) :
    0 ≤ polar f castQ v d ∧ (polar f castQ v d = 0 ↔ singular f v) := by
  obtain ⟨U,hU,op,hd⟩ := mem_nhds_iff.mp pos
  have sg := grad_zero f hz pos
  have near := line_near d v (op.mem_nhds hd)
  have neg := line_near d (-v) (op.mem_nhds hd)
  obtain ⟨t,ht,hp,hm⟩ := (frequently_gt_nhds (a:=(0:ℝ))).and_eventually (near.and neg) |>.exists
  have hm' : d + (-t) • v ∈ U := by simpa only [smul_neg,neg_smul] using hm
  have plus := hU hp
  have minus := hU hm'
  change (0:ℝ) ≤ cubic f castQ (d + t • v) at plus
  change (0:ℝ) ≤ cubic f castQ (d + (-t) • v) at minus
  rw [along,hz,sg v] at plus minus
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  have lower : 0 ≤ polar f castQ v d := by
    apply nonneg_of_mul_nonneg_right (a:=t^2) _ ht2
    nlinarith only [plus,minus]
  refine ⟨lower, ⟨fun h => ?_, fun hv => hv d⟩⟩
  rw [h] at plus minus
  have cube : cubic f castQ v=0 := by
    apply (mul_eq_zero.mp (show t^3*cubic f castQ v=0 by nlinarith only [plus,minus])).resolve_left
    exact pow_ne_zero _ ht.ne'
  have zeros (s : ℝ) : cubic f castQ (d+s • v)=0 := by simp [along,hz,sg v,h,cube]
  have nearby (x : Vec n ℝ) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, 0 ≤ cubic f castQ y :=
    Filter.mem_of_superset (op.mem_nhds hx) hU
  have s₁ := grad_zero f (zeros t) (nearby _ hp)
  have s₂ := grad_zero f (zeros (-t)) (nearby _ hm')
  intro w
  have pair := polar_pair f d v w t
  rw [s₁ w,s₂ w,sg w] at pair
  exact (mul_eq_zero.mp (show (2*t^2) * polar f castQ v w=0 by linarith only [pair])).resolve_left (by positivity)

/-- The submodule is constructed from the objective and the point. -/
def nullSpace (f : Objective n) (d : Vec n ℝ) (psd : ∀ v, 0 ≤ polar f castQ v d) :
    Submodule ℝ (Vec n ℝ) where
  carrier := {x | polar f castQ x d = 0}
  zero_mem' := by simpa using polar_smul f (0 : Vec n ℝ) d 0
  add_mem' {x y} hx hy := by
    change polar f castQ x d = 0 at hx
    change polar f castQ y d = 0 at hy
    have eq := polar_pair f x y d 1
    simp only [one_smul,neg_one_smul,hx,hy,mul_zero,add_zero] at eq
    exact le_antisymm (by linarith only [eq,psd (x + -y)]) (psd _)
  smul_mem' t x hx := by
    change polar f castQ x d = 0 at hx
    simp [polar_smul,hx]

theorem real_locus (f : Objective n) {d : Vec n ℝ}
    (hz : cubic f castQ d = 0) (pos : ∀ᶠ x in 𝓝 d, 0 ≤ cubic f castQ x) :
    ∃ S : Submodule ℝ (Vec n ℝ), d ∈ S ∧
      (∀ v, v ∈ S ↔ singular f v) ∧ (∀ v, v ∉ S → 0 < polar f castQ v d) := by
  let h := transverse f hz pos
  let S := nullSpace f d (fun v => (h v).1)
  refine ⟨S,(h d).2.mpr (grad_zero f hz pos),fun v => (h v).2,?_⟩
  intro v hv
  exact lt_of_le_of_ne (h v).1 (Ne.symm hv)

theorem rank_four (f : Objective 4) {d : Vec 4 ℝ} (nd : d ≠ 0)
    (hz : cubic f castQ d = 0) (pos : ∀ᶠ x in 𝓝 d, 0 ≤ cubic f castQ x)
    (irr : Irreducible (leading f : Poly 4 ℝ)) :
    (∀ v, v ∉ Submodule.span ℝ {d} → 0 < polar f castQ v d) ∨
    ∃ S : Submodule ℝ (Vec 4 ℝ), Module.finrank ℝ S = 2 ∧ d ∈ S ∧
      (∀ v, v ∈ S ↔ singular f v) ∧ (∀ v, v ∉ S → 0 < polar f castQ v d) := by
  obtain ⟨S,hd,hs,hp⟩ := real_locus f hz pos
  have cap := codimension f S S (fun x hx => (hs x).mp hx) (fun x hx => (hs x).mp hx) irr
  rw [sup_idem] at cap
  by_cases dim : Module.finrank ℝ S = 2
  · exact Or.inr ⟨S,dim,hd,hs,hp⟩
  left
  have eq : Submodule.span ℝ {d} = S :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
      (by rw [finrank_span_singleton nd]; omega)
  simpa only [eq] using hp

end CubicSurfaceLocus

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceLocus.transverse,
    `CubicSurfaceLocus.real_locus,
    `CubicSurfaceLocus.rank_four]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
