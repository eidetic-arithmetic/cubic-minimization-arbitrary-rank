import CubicQuaternaryContactField
namespace CubicTernaryResidual
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicSingularJoins CubicSurfaceField
open CubicPenaltyLimit CubicExactCriticalChart CubicIntegralChart CubicCriticalQuartic CubicCriticalTail CubicGeometricJets
open CubicShiftedJets CubicCompactInequality CubicSecondOrder

theorem unique {K : Type*} [Field K] [CharZero K] (f : Objective 3) (irr : Irreducible (CubicSingularJoins.leading f : Poly 3 K))
    (j : Fin 3) (x y : Vec 3 K) (sx : singular f x) (sy : singular f y) (a : x j=1) (b : y j=1) : y=x := by
  let U := Submodule.span K {x}
  let W := Submodule.span K {y}
  have sub (z : Vec 3 K) (h : singular f z) : ∀ w∈Submodule.span K {z},singular f w := by
    intro w hw; obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact CubicSurfaceNodes.scaled f z h t
  have cap := codimension f U W (sub x sx) (sub y sy) irr
  have xn : x≠0 := fun h => one_ne_zero (a.symm.trans (congrFun h j))
  have d : Module.finrank K U=1 := finrank_span_singleton xn
  have same : U=U⊔W := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have mem : y∈U := by rw [same]; exact (le_sup_right : W≤U⊔W) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp mem
  have h := congrFun e j
  change t*x j=y j at h
  rw [a,b,mul_one] at h; simpa [h] using e.symm

theorem rational_point (f : Objective 3) (irr : Irreducible (CubicSingularJoins.leading f : Poly 3 ℂ))
    (j : Fin 3) (x : Vec 3 ℝ) (sx : singular f x) (norm : x j=1) : ∃ v : Fin 3 → ℚ,∀ i,(v i:ℝ)=x i := by
  let T : Set (Fin 3 × ℚ) := {(j,1)}
  let X := Complex.ofRealHom ∘ x
  have sg : singular f X := (map_singular Complex.ofRealHom f x).mpr sx
  have hx : X j=1 := by simp [X,norm]
  have mem : X∈sectionSet ℂ f T := by simp [sectionSet,T,sg,hx]
  have rat := rational_of_unique f T X mem (fun y hy => by
    have v : singular f y ∧ y j=1 := by simpa [sectionSet,T] using hy
    exact unique f irr j X y sg v.1 hx v.2)
  choose v eq using rat
  exact ⟨v,fun i => Complex.ofReal_injective (by simpa [X] using eq i)⟩

theorem geometric_reducibility (f : Input 3) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (ex : Exceptional f (CubicShortConeDirection.multiplier*(S+1))) :
    ¬Irreducible (CubicSingularJoins.leading (objective f) : Poly 3 ℂ) := by
  intro irr
  obtain ⟨_,_,_,no,cop,q,x,sh,c,g,b⟩ := ex
  obtain ⟨j,top⟩ := sh.2
  have cc : copositive (objective f) := fun y nn => (CubicGeometricJets.leading f y) ▸ cop y nn
  have hx : x∈locus (test f j) := ⟨sh.1,(CubicCriticalQuartic.zero _ _ _ (cop x sh.1.1)).mpr ⟨c,g,b,top⟩⟩
  obtain ⟨sx,_⟩ := CubicQuaternaryContactField.singular_at f j cc x hx
  obtain ⟨v,eq⟩ := rational_point (objective f) irr j x sx top
  have finite : (locus (test f j)).Finite := by
    apply (Set.finite_singleton x).subset
    intro y hy
    obtain ⟨sy,one⟩ := CubicQuaternaryContactField.singular_at f j cc y hy
    have e := unique (objective f) irr j (Complex.ofRealHom ∘ x) (Complex.ofRealHom ∘ y)
      ((map_singular _ _ _).mpr sx) ((map_singular _ _ _).mpr sy) (by simp [top]) (by simp [one])
    exact funext fun i => Complex.ofReal_injective (congrFun e i)
  exact no (CubicIsolatedContactHeight.short f (by decide) j S m cop finite x hx v eq)
end CubicTernaryResidual
