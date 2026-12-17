import CubicGeometricRadical

namespace CubicRationalEnvelope
open CubicPolyhedra CubicSingularJoins CubicGaloisDescent CubicGeometricRadical
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
def conjugateSpace (σ : K ≃ₐ[ℚ] K) (U : Submodule K (Vec n K)) : Submodule K (Vec n K) where
  carrier := {x | act σ x∈U}
  zero_mem' := by
    change act σ (0 : Vec n K)∈U
    rw [show act σ (0 : Vec n K)=0 by ext j; simp [act]]; exact U.zero_mem
  add_mem' {x y} hx hy := by
    change act σ (x+y)∈U
    rw [show act σ (x+y)=act σ x+act σ y by ext j; simp [act]]; exact U.add_mem hx hy
  smul_mem' c x hx := by
    change act σ (c • x)∈U
    rw [show act σ (c • x)=(σ c) • act σ x by ext j; simp [act,smul_eq_mul]]; exact U.smul_mem _ hx
def envelope (U : Submodule K (Vec n K)) := ⨆ σ : K ≃ₐ[ℚ] K,conjugateSpace σ U
theorem contains (U : Submodule K (Vec n K)) : U≤envelope U := by
  intro x hx
  apply le_iSup (fun σ => conjugateSpace σ U) (AlgEquiv.refl (R:=ℚ) (A₁:=K))
  exact hx
theorem stable (U : Submodule K (Vec n K)) (σ : K ≃ₐ[ℚ] K) (x : Vec n K) (hx : x∈envelope U) :
    act σ x∈envelope U := by
  have sub : envelope U≤conjugateSpace σ (envelope U) := by
    apply iSup_le
    intro τ y hy
    change act τ y∈U at hy
    change act σ y∈envelope U
    apply le_iSup (fun t => conjugateSpace t U) (σ.symm.trans τ)
    change act (σ.symm.trans τ) (act σ y)∈U
    rw [show act (σ.symm.trans τ) (act σ y)=act τ y by ext j; simp [act]]; exact hy
  exact sub hx
def conjugateEquiv (σ : K ≃ₐ[ℚ] K) (U : Submodule K (Vec n K)) : conjugateSpace σ U ≃ₗ[ℚ] U where
  toFun x := ⟨act σ x,x.2⟩
  invFun x := ⟨act σ.symm x,by change act σ (act σ.symm x.val)∈U; rw [show act σ (act σ.symm x.val)=x.val by ext j; simp [act]]; exact x.2⟩
  left_inv x := by ext i; simp [act]
  right_inv x := by ext i; simp [act]
  map_add' x y := by ext i; simp [act]
  map_smul' c x := by ext i; simp [act,Algebra.smul_def]
theorem dimension [FiniteDimensional ℚ K] (σ : K ≃ₐ[ℚ] K) (U : Submodule K (Vec n K)) :
    Module.finrank K (conjugateSpace σ U)=Module.finrank K U := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R:=ℚ) (M:=K))
  rw [Module.finrank_mul_finrank,Module.finrank_mul_finrank]
  exact (conjugateEquiv σ U).finrank_eq
theorem quintary [FiniteDimensional ℚ K] [IsGalois ℚ K] (f : Objective 5) (U : Submodule K (Vec 5 K))
    (hu : ∀ x∈U,singular f x) (d : Module.finrank K U=2)
    (hir : Irreducible (leading f : Poly 5 K)) (no : CubicBoundedRadical.find f=none) :
    U≤envelope U ∧ envelope U≠⊤ ∧ Submodule.span K (rationalPoints (envelope U))=envelope U := by
  refine ⟨contains U,no_full_span (fun σ => conjugateSpace σ U) f ?_ hir (fun σ => (dimension σ U).trans d) no,
    rational_span _ (stable U)⟩
  intro σ x hx
  have h := conjugate σ.symm f (act σ x) (hu _ hx)
  rw [show act σ.symm (act σ x)=x by ext j; simp [act]] at h; exact h
def equation (a : Point n) : Vec n K →ₗ[K] K :=
  { toFun x := ∑ j,(a j:K)*x j
    map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [smul_eq_mul,Finset.mul_sum,mul_left_comm] }

/-- Extract an actual integral normal for a proper rationally spanned space. -/
theorem integer_normal (S : Submodule K (Vec n K)) (proper : S≠⊤)
    (defined : Submodule.span K (rationalPoints S)=S) :
    ∃ a : Point n,a≠0 ∧ S≤LinearMap.ker (equation a) := by
  classical
  obtain ⟨l,ln,lk⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr proper) inferInstance
  let b := Pi.basisFun K (Fin n)
  obtain ⟨k,hk⟩ : ∃ k,l (b k)≠0 := by
    by_contra! h; apply ln; apply b.ext; intro j; exact h j
  obtain ⟨m,mk,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem (p:=(⊥ : Submodule ℚ K))
    (x:=l (b k)) (by simpa using hk) inferInstance
  let q : Vec n ℚ := fun i => m (l (b i))
  let a := OneRecessionDirection.integral q
  refine ⟨a,fun e => OneRecessionDirection.integral_ne (d:=q) mk (congrFun e k),?_⟩
  rw [←defined]; apply Submodule.span_le.mpr
  rintro x ⟨hx,w,rfl⟩
  have zero : l (fun j => (w j:K))=0 := by
    have mem : l (fun j => (w j:K)) ∈ S.map l := Submodule.mem_map_of_mem hx
    rw [lk] at mem; exact mem
  have pair (i) : m ((w i:K)*l (b i))=w i*q i := by
    simpa [q,Algebra.smul_def] using m.map_smul (w i) (l (b i))
  have eq : (∑ i,w i*q i)=0 := by
    rw [←map_zero m,←zero,←b.sum_repr (fun j => (w j:K)),map_sum,map_sum]
    apply Finset.sum_congr rfl; intro i _; rw [map_smul]; exact (pair i).symm
  have eq' : (∑ i,(a i:ℚ)*w i)=0 := by
    simp only [a,OneRecessionDirection.integral_eq,mul_right_comm (q _) _ (w _)]
    calc
      _ = (∑ i,w i*q i)*OneRecessionDirection.denominator q := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [eq,zero_mul]
  change ∑ i,(a i:K)*(w i:K)=0
  exact_mod_cast eq'

theorem quintary_normal [FiniteDimensional ℚ K] [IsGalois ℚ K] (f : Objective 5)
    (U : Submodule K (Vec 5 K)) (hu : ∀ x∈U,singular f x) (d : Module.finrank K U=2)
    (hir : Irreducible (leading f : Poly 5 K)) (no : CubicBoundedRadical.find f=none) :
    ∃ a : Point 5,a≠0 ∧ U≤LinearMap.ker (equation a) := by
  obtain ⟨incl,proper,rat⟩ := quintary f U hu d hir no
  obtain ⟨a,nz,h⟩ := integer_normal _ proper rat
  exact ⟨a,nz,incl.trans h⟩
end CubicRationalEnvelope

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicRationalEnvelope.contains,
    `CubicRationalEnvelope.stable,
    `CubicRationalEnvelope.dimension,
    `CubicRationalEnvelope.quintary,
    `CubicRationalEnvelope.integer_normal,
    `CubicRationalEnvelope.quintary_normal]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
