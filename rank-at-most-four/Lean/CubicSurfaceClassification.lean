import CubicSurfaceField

/-! Classification of a locally nonnegative irrational zero on a rational cubic surface. -/
namespace CubicSurfaceClassification
open CubicPolyhedra CubicSingularJoins CubicGaloisDescent CubicRationalEnvelope
open CubicSurfaceField CubicSurfaceNodes NumberField

theorem plane_coordinates (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (j : Fin 4) (d : Vec 4 ℂ) (one : d j=1) (sg : singular f d) (bad : ¬NoSingularPlane f ℂ) :
    ∃ S : Submodule ℂ (Vec 4 ℂ), Module.finrank ℂ S=2 ∧
      Submodule.span ℂ (rationalPoints S)=S ∧ (∀ x,singular f x ↔ x ∈ S) ∧
      ∃ k : Fin 4, ∃ A B : Vec 4 ℚ, ∀ y : Vec 4 ℂ,
        y∈S ↔ ∀ i, y i=y j*(A i:ℂ)+y k*(B i:ℂ) := by
  classical
  unfold NoSingularPlane at bad
  push_neg at bad
  obtain ⟨S,hs,large⟩ := bad
  have cap := codimension f S S hs hs irr
  rw [sup_idem] at cap
  have dim : Module.finrank ℂ S=2 := by omega
  have loc := maximal_locus f S hs irr (by omega)
  have hd := (loc d).mp sg
  have dn : d≠0 := fun h => one_ne_zero (one.symm.trans (congrFun h j))
  obtain ⟨x,hx,out⟩ : ∃ x ∈ S, x ∉ Submodule.span ℂ {d} := by
    by_contra! h
    have le := Submodule.finrank_mono (show S≤Submodule.span ℂ {d} from fun z hz => h z hz)
    rw [dim,finrank_span_singleton dn] at le; omega
  let w := x-x j • d
  have wn : w≠0 := fun eq => out (Submodule.mem_span_singleton.mpr ⟨x j,(sub_eq_zero.mp eq).symm⟩)
  obtain ⟨k,hk⟩ : ∃ k,w k≠0 := by by_contra! h; exact wn (funext h)
  let b := (w k)⁻¹ • w
  let a := d-d k • b
  have bs : b ∈ S := S.smul_mem _ (S.sub_mem hx (S.smul_mem _ hd))
  have as' : a ∈ S := S.sub_mem hd (S.smul_mem _ bs)
  have wj : w j=0 := by simp [w,one]
  have bj : b j=0 := by simp [b,wj]
  have bk : b k=1 := by simp [b,hk]
  have aj : a j=1 := by simp [a,bj,one]
  have ak : a k=0 := by simp [a,bk]
  let B : Fin 2 → Vec 4 ℂ := ![a,b]
  have ind : LinearIndependent ℂ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    rw [Fin.sum_univ_two] at h
    have hj := congrFun h j
    have hl := congrFun h k
    fin_cases i
    · simpa [B,aj,bj] using hj
    · simpa [B,ak,bk] using hl
  have span : Submodule.span ℂ (Set.range B)=S := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_)
    · rw [dim,finrank_span_eq_card ind,Fintype.card_fin]
    · rintro _ ⟨i,rfl⟩
      fin_cases i <;> assumption
  have repr (y : Vec 4 ℂ) (hy : y∈S) : y=y j • a+y k • b := by
    rw [←span] at hy
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
    simp [Fin.sum_univ_two,B,aj,ak,bj,bk]
  have rational (y : Vec 4 ℂ) (hy : y∈S) (s t : ℚ) (ej : y j=(s:ℂ)) (ek : y k=(t:ℂ)) :
      y∈rationalPoints S := by
    let T : Set (Fin 4 × ℚ) := {(j,s),(k,t)}
    have mem : y ∈ sectionSet ℂ f T :=
      ⟨hs _ hy, by rintro p (rfl|hp); exact ej; obtain rfl := Set.mem_singleton_iff.mp hp; exact ek⟩
    have un (z : Vec 4 ℂ) (hz : z∈sectionSet ℂ f T) : z=y := by
      have zj := hz.2 (j,s) (by simp [T])
      have zk := hz.2 (k,t) (by simp [T])
      calc
        z = z j • a + z k • b := repr z ((loc _).mp hz.1)
        _ = y j • a+y k • b := by rw [zj,zk,ej,ek]
        _ = y := (repr y hy).symm
    choose q eq using rational_of_unique f T y mem un
    exact ⟨hy,q,funext (fun i => (eq i).symm)⟩
  obtain ⟨_,A,hA⟩ := rational a as' 1 0 (by simpa using aj) (by simpa using ak)
  obtain ⟨_,B,hB⟩ := rational b bs 0 1 (by simpa using bj) (by simpa using bk)
  have graph (y : Vec 4 ℂ) : y∈S ↔ ∀ i,y i=y j*(A i:ℂ)+y k*(B i:ℂ) := by
    constructor
    · intro hy i; simpa [hA,hB] using congrFun (repr y hy) i
    · intro he
      have ey : y=y j • a+y k • b := funext (fun i => by simpa [hA,hB] using he i)
      rw [ey]; exact S.add_mem (S.smul_mem _ as') (S.smul_mem _ bs)
  refine ⟨S,dim,le_antisymm (Submodule.span_le.mpr (fun _ h => h.1)) ?_,loc,k,A,B,graph⟩
  conv_lhs => rw [←span]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩; fin_cases i
  · exact rational a as' 1 0 (by simpa using aj) (by simpa using ak)
  · exact rational b bs 0 1 (by simpa using bj) (by simpa using bk)

noncomputable abbrev conjugateSpan (d : Vec 4 ℝ) := Submodule.span ℂ
  (Set.range (fun φ : coordField d →+* ℂ => φ ∘ coord d))

/-- The span of the three conjugates is exactly the kernel of an integral row. -/
theorem integral_envelope (d : Vec 4 ℝ) [NumberField (coordField d)]
    (deg : Module.finrank ℚ (coordField d)=3)
    (ind : LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d)) :
    Module.finrank ℂ (conjugateSpan d)=3 ∧
      ∃ a : Point 4, a≠0 ∧ conjugateSpan d=LinearMap.ker (equation (K:=ℂ) a) := by
  classical
  have dim := finrank_span_eq_card ind
  rw [Embeddings.card,deg] at dim
  refine ⟨dim,?_⟩
  have dep : ¬ LinearIndependent ℚ (coord d) := by
    intro hi; have cap := hi.fintype_card_le_finrank; rw [deg,Fintype.card_fin] at cap; omega
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨q,zero,k,hk⟩ := dep
  let a := OneRecessionDirection.integral q
  have nz := OneRecessionDirection.integral_ne hk
  have scal (i) : (a i:ℂ)=(q i:ℂ)*(OneRecessionDirection.denominator q:ℂ) := by
    exact_mod_cast OneRecessionDirection.integral_eq q i
  have incl : conjugateSpan d ≤ LinearMap.ker (equation (K:=ℂ) a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,rfl⟩
    have h (i) : φ (q i • coord d i)=(q i:ℂ)*φ (coord d i) := by simp [Algebra.smul_def]
    have sum := congrArg φ zero
    simp only [map_sum,h,map_zero] at sum
    change ∑ i,(a i:ℂ)*φ (coord d i)=0
    simp only [scal]
    calc
      _ = (∑ i,(q i:ℂ)*φ (coord d i))*(OneRecessionDirection.denominator q:ℂ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [sum,zero_mul]
  have proper : LinearMap.ker (equation (K:=ℂ) a) ≠ ⊤ := by
    intro eq
    have mem : (Pi.basisFun ℂ (Fin 4)) k ∈ LinearMap.ker (equation (K:=ℂ) a) :=
      eq ▸ Submodule.mem_top
    change ∑ i, (a i:ℂ)*((Pi.basisFun ℂ (Fin 4)) k i)=0 at mem
    have e : (a k:ℂ)=0 := by simpa [Pi.basisFun_apply,Pi.single_apply,mul_ite] using mem
    exact nz (by exact_mod_cast e)
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  simp only [finrank_top,Module.finrank_fin_fun] at cap
  refine ⟨a,fun eq => nz (congrFun eq k),Submodule.eq_of_le_of_finrank_le incl ?_⟩
  change Module.finrank ℂ (conjugateSpan d) = 3 at dim
  rw [dim]
  exact Nat.le_of_lt_succ cap

/-- The surface lemma from the raw leading form at a normalized irrational real zero.
Neither algebraicity, a bound on the node count, nor a singular plane is input. -/
theorem surface (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ)
    (one : d j=1) (irrational : ¬ ∀ i, ∃ q : ℚ, (q:ℝ)=d i)
    (hz : cubic f castQ d=0) (pos : ∀ᶠ x in nhds d, 0≤cubic f castQ x)
    (irr : Irreducible (leading f : Poly 4 ℂ)) :
    (∃ S : Submodule ℂ (Vec 4 ℂ), Module.finrank ℂ S=2 ∧
      Submodule.span ℂ (rationalPoints S)=S ∧ ∀ x,singular f x ↔ x∈S) ∨
    ∃ _ : NumberField (coordField d), Module.finrank ℚ (coordField d)=3 ∧
      InfinitePlace.nrRealPlaces (coordField d)=1 ∧
      (∀ x, x ∉ Submodule.span ℝ {d} → 0 < polar f castQ x d) ∧
      LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d) ∧
      (∀ φ : coordField d →+* ℂ, singular f (φ ∘ coord d)) ∧
      Module.finrank ℂ (conjugateSpan d)=3 ∧
      ∃ a : Point 4, a≠0 ∧ conjugateSpan d=LinearMap.ker (equation (K:=ℂ) a) := by
  classical
  obtain ⟨S,hd,hs,_⟩ := CubicSurfaceLocus.real_locus f hz pos
  have sg := (hs d).mp hd
  by_cases isol : NoSingularPlane f ℂ
  · right
    obtain ⟨nf,deg,r,ind,ordinary⟩ := isolated_field f j d one hz pos irr isol
    letI := nf
    have three := deg.resolve_left (fun h => irrational (fun i => by
      have m : d i∈coordField d := (coord d i).property
      rw [IntermediateField.finrank_eq_one_iff.mp h] at m
      exact IntermediateField.mem_bot.mp m))
    refine ⟨nf,three,r,ordinary,ind,fun φ => ?_,integral_envelope d three ind⟩
    exact (map_singular φ f _).mpr ((map_singular (algebraMap (coordField d) ℝ) f _).mp sg)
  · obtain ⟨P,dim,rp,loc,_⟩ := plane_coordinates f irr j (Complex.ofRealHom ∘ d)
      (by simp [one]) ((map_singular _ f _).mpr sg) isol
    exact Or.inl ⟨P,dim,rp,loc⟩

end CubicSurfaceClassification

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceClassification.plane_coordinates, `CubicSurfaceClassification.integral_envelope,
    `CubicSurfaceClassification.surface]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
