import CubicSurfaceNodes
import CubicSurfaceLocus
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.AlgebraicClosure

/-! Recovering algebraic coordinates and the degree of the normalized singular point. -/
namespace CubicSurfaceField
open CubicPolyhedra CubicSingularJoins CubicGeometricRadical MvPolynomial
variable {n : ℕ}

private def unitVec {R : Type*} [Zero R] [One R] (i : Fin n) : Vec n R :=
  fun j => if i=j then 1 else 0

private theorem map_tri {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L)
    (c : ℚ → R) (f : Objective n) (x y z : Vec n R) :
    φ (tri f c x y z)=tri f (φ ∘ c) (φ ∘ x) (φ ∘ y) (φ ∘ z) := by
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    change φ (c p.1*atom x y z p.2 + tri ps c x y z)=
      φ (c p.1)*atom (φ ∘ x) (φ ∘ y) (φ ∘ z) p.2 + tri ps (φ ∘ c) (φ ∘ x) (φ ∘ y) (φ ∘ z)
    rw [map_add,map_mul,ih]
    cases e : p.2 <;> simp [atom,Function.comp_def]

private theorem map_polar {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L)
    (c : ℚ → R) (f : Objective n) (x y : Vec n R) :
    φ (polar f c x y)=polar f (φ ∘ c) (φ ∘ x) (φ ∘ y) := by
  simp only [polar,map_add,map_tri]

theorem polar_cast {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) (f : Objective n) (x y : Vec n K) :
    φ (polar f castQ x y)=polar f castQ (φ ∘ x) (φ ∘ y) := by
  rw [map_polar]
  have eq : φ ∘ (castQ : ℚ → K) = castQ := by funext q; simp [Function.comp_def,castQ]
  rw [eq]

theorem cubic_cast {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) (f : Objective n) (x : Vec n K) :
    φ (cubic f castQ x)=cubic f castQ (φ ∘ x) := by
  rw [cubic,map_tri]
  have eq : φ ∘ (castQ : ℚ → K) = castQ := by funext q; simp [Function.comp_def,castQ]
  rw [eq]; rfl

theorem mixed_cast {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) (f : Objective n) (x y z : Vec n K) :
    φ (CubicSurfaceNodes.mixed f x y z)=CubicSurfaceNodes.mixed f (φ ∘ x) (φ ∘ y) (φ ∘ z) := by
  have eq : φ ∘ (castQ : ℚ → K) = castQ := by funext q; simp [Function.comp_def,castQ]
  simp only [CubicSurfaceNodes.mixed,map_add,map_tri,eq]

private theorem axes {K : Type*} [Field K] [CharZero K] (f : Objective n) (x : Vec n K) :
    singular f x ↔ ∀ i,polar f castQ x (unitVec i)=0 := by
  refine ⟨fun h i => h _,fun h v => ?_⟩
  let l := directionForm f x
  have h0 (i) : l ((Pi.basisFun K (Fin n)) i)=0 := by
    have hvec : (Pi.basisFun K (Fin n)) i = unitVec i := by
      ext k; simp [Pi.basisFun_apply,Pi.single_apply,unitVec,eq_comm]
    rw [hvec]; exact h i
  change l v = 0
  rw [←(Pi.basisFun K (Fin n)).sum_repr v,map_sum]
  simp only [map_smul,h0,smul_zero,Finset.sum_const_zero]

theorem map_singular {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) (f : Objective n) (x : Vec n K) :
    singular f (φ ∘ x) ↔ singular f x := by
  have eq (i : Fin n) : φ (polar f castQ x (unitVec i)) =
      polar f castQ (φ ∘ x) (unitVec i) := by
    rw [map_polar]
    congr 1
    · funext q; simp [Function.comp_def,castQ]
    · funext k; simp [Function.comp_def,unitVec,apply_ite]
  simp only [axes,←eq,map_eq_zero]

/-- Rational coordinate constraints on singular vectors. -/
def sectionSet (K : Type*) [Field K] (f : Objective n) (T : Set (Fin n × ℚ)) :
    Set (Vec n K) := {x | singular f x ∧ ∀ p∈T,x p.1=(p.2:K)}

private theorem section_map {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) (f : Objective n) (T : Set (Fin n × ℚ)) (x : Vec n K) :
    φ ∘ x ∈ sectionSet L f T ↔ x ∈ sectionSet K f T := by
  change (singular f (φ ∘ x) ∧ _) ↔ _
  rw [map_singular]
  refine and_congr_right fun _ => ⟨fun h p hp => φ.injective ?_,fun h p hp => ?_⟩
  · simpa using h p hp
  · change φ (x p.1)=_; rw [h p hp,map_ratCast]

/-- A finite system's finite algebraic-closure locus has no new coordinates after field
extension. Apply the Nullstellensatz to the product of the coordinate differences. -/
private theorem finite_locus {A L : Type*} [Field A] [IsAlgClosed A] [Field L] [Algebra A L]
    (x : Vec n L) (I : Ideal (Poly n A))
    (vanish : ∀ p∈I,aeval x p=0) (finite : (zeroLocus I).Finite) (j : Fin n) :
    ∃ a : A, algebraMap A L a=x j := by
  classical
  let pts := finite.toFinset
  let P : Poly n A := ∏ y ∈ pts,(X j-C (y j))
  have hp : P ∈ vanishingIdeal (zeroLocus I) := by
    intro y hy
    simp only [P,map_prod,map_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (finite.mem_toFinset.mpr hy) (sub_self _)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hp
  obtain ⟨k,hk⟩ := hp
  have zero := vanish _ hk
  rw [map_pow] at zero
  have prod := (pow_eq_zero_iff'.mp zero).1
  simp only [P,map_prod,map_sub,aeval_X,aeval_C] at prod
  obtain ⟨y,_,h⟩ := Finset.prod_eq_zero_iff.mp prod
  exact ⟨y j,(sub_eq_zero.mp h).symm⟩

private noncomputable def partialPoly (A : Type*) [Field A] (f : Objective n) (i : Fin n) :
    Poly n A := polar f (fun q => C (q:A)) X (unitVec i)

private theorem partial_spec {A L : Type*} [Field A] [Field L] [CharZero A] [CharZero L]
    [Algebra A L] (f : Objective n) (x : Vec n L) (i : Fin n) :
    aeval x (partialPoly A f i)=polar f castQ x (unitVec i) := by
  change (aeval x).toRingHom (polar f _ _ _)=_
  rw [map_polar]
  congr 1
  · funext q; simp [Function.comp_def,castQ]
  · funext k; simp [Function.comp_def]
  · funext k; simp [Function.comp_def,unitVec,apply_ite]

/-- Every complex coordinate of a point in a finite rationally sliced singular locus
is algebraic over the rationals. -/
theorem algebraic_of_finite (f : Objective n) (T : Set (Fin n × ℚ))
    (finite : (sectionSet ℂ f T).Finite) (x : Vec n ℂ) (hx : x ∈ sectionSet ℂ f T)
    (j : Fin n) : x j ∈ algebraicClosure ℚ ℂ := by
  classical
  let A := algebraicClosure ℚ ℂ
  letI : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let I := RingHom.ker (aeval (R:=A) x).toRingHom
  have contained : zeroLocus I ⊆ sectionSet A f T := by
    intro y hy
    refine ⟨(axes f y).mpr (fun i => ?_),fun p hp => ?_⟩
    · have mem : partialPoly A f i ∈ I := by
        change aeval x (partialPoly A f i)=0
        rw [partial_spec]; exact (axes f x).mp hx.1 i
      have h := hy _ mem
      rw [←partial_spec (A:=A)]
      exact h
    · have mem : X p.1-C (p.2:A) ∈ I := by
        change aeval x (X p.1-C (p.2:A))=0
        simp [hx.2 p hp]
      simpa using sub_eq_zero.mp (show y p.1-(p.2:A)=0 by simpa using hy _ mem)
  have inj : Function.Injective (fun y : Vec n A => (algebraMap A ℂ) ∘ y) :=
    fun _ _ eq => funext (fun i => (algebraMap A ℂ).injective (congrFun eq i))
  have hfin := finite.preimage inj.injOn
  have sub : zeroLocus I ⊆ (fun y : Vec n A => (algebraMap A ℂ) ∘ y) ⁻¹' sectionSet ℂ f T :=
    fun y hy => (section_map _ f T y).mpr (contained hy)
  obtain ⟨a,ha⟩ := finite_locus x I (fun _ h => h) (hfin.subset sub) j
  rw [←ha]; exact a.property


open NumberField CubicSurfaceNodes

abbrev coordField {L : Type*} [Field L] [CharZero L] (x : Vec n L) :=
  IntermediateField.adjoin ℚ (Set.range x)

def coord {L : Type*} [Field L] [CharZero L] (x : Vec n L) (i : Fin n) : coordField x :=
  ⟨x i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

private theorem embeddings_injective {L E : Type*} [Field L] [CharZero L] [Field E] [CharZero E]
    (x : Vec n L) : Function.Injective (fun φ : coordField x →+* E => φ ∘ coord x) := by
  intro φ ψ eq
  apply (RingHom.equivRatAlgHom : (_ →+* E) ≃ (_ →ₐ[ℚ] E)).injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨i,rfl⟩
  exact congrFun eq i

private theorem lift_section {L E : Type*} [Field L] [CharZero L] [Field E] [CharZero E]
    (f : Objective n) (T : Set (Fin n × ℚ)) {x : Vec n L} (hx : x ∈ sectionSet L f T)
    (φ : coordField x →+* E) : φ ∘ coord x ∈ sectionSet E f T :=
  (section_map φ f T _).mpr ((section_map (algebraMap (coordField x) L) f T _).mp hx)

/-- Uniqueness of a rationally constrained complex singular point gives rational
coordinates, including in a positive-dimensional singular locus. -/
theorem rational_of_unique (f : Objective n) (T : Set (Fin n × ℚ)) (x : Vec n ℂ)
    (hx : x ∈ sectionSet ℂ f T) (unique : ∀ y∈sectionSet ℂ f T, y=x) :
    ∀ i, ∃ q : ℚ,(q:ℂ)=x i := by
  classical
  have fin : (sectionSet ℂ f T).Finite := (Set.finite_singleton x).subset (fun y hy => unique y hy)
  letI : FiniteDimensional ℚ (coordField x) := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i,rfl⟩; exact algebraic_of_finite f T fin x hx i)
  letI : NumberField (coordField x) := {}
  have all : Subsingleton (coordField x →+* ℂ) := ⟨fun φ ψ => embeddings_injective x
    ((unique _ (lift_section f T hx φ)).trans (unique _ (lift_section f T hx ψ)).symm)⟩
  have deg : Module.finrank ℚ (coordField x) = 1 := by
    rw [←Embeddings.card (coordField x) ℂ]
    exact Fintype.card_eq_one_iff.mpr ⟨algebraMap _ _,fun _ => Subsingleton.elim ..⟩
  have bot := IntermediateField.finrank_eq_one_iff.mp deg
  intro i
  have m : x i ∈ coordField x := (coord x i).property
  rw [bot] at m
  exact IntermediateField.mem_bot.mp m

private def slice (j : Fin 4) : Set (Fin 4 × ℚ) := {(j,1)}

private theorem slice_mem {L : Type*} [Field L] (f : Objective 4) (j : Fin 4) (x : Vec 4 L) :
    x ∈ sectionSet L f (slice j) ↔ singular f x ∧ x j=1 := by
  simp [sectionSet,slice]

private theorem finite_chart (f : Objective 4) (irr : Irreducible (leading f : Poly 4 ℂ))
    (isol : NoSingularPlane f ℂ) (j : Fin 4) : (sectionSet ℂ f (slice j)).Finite := by
  classical
  by_contra hinf
  let e := (Set.Infinite.natEmbedding _ hinf)
  let v (i : Fin 5) := (e i.val).val
  have he (i) := (slice_mem f j (v i)).mp (e i.val).property
  have ind := independent f irr isol j v (fun i => (he i).2)
    (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)) (fun i => (he i).1)
  have cap := ind.fintype_card_le_finrank
  simp [Vec] at cap

/-- A positive semidefinite reversed polar at one real singular point forces
every other real singular point to lie on the same projective ray when the
complex singular locus contains no projective line. -/
theorem unique_of_semidefinite (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ)
    (one : d j=1) (sd : singular f d) (psd : ∀ z,0≤polar f castQ z d)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (iso : NoSingularPlane f ℂ)
    (y : Vec 4 ℝ) (sy : singular f y) : y=y j • d := by
  classical
  have cross (z : Vec 4 ℝ) : mixed f d y z=0 := by
    have h (t : ℝ) := psd (t • y+z)
    have formula (t : ℝ) := quadratic_expansion f y z d d t 1 0
    simp only [one_smul,zero_smul,add_zero,sy d,one_pow,zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,one_mul,mul_one,zero_add] at formula
    have same : mixed f d y z=mixed f y z d := by unfold mixed; ring
    rw [same]; by_contra nz
    let t := -(polar f castQ z d+1)/mixed f y z d
    have impossible := h t; rw [formula] at impossible
    have cancel : t*mixed f y z d= -(polar f castQ z d+1) := div_mul_cancel₀ _ nz
    linarith
  have line (a b : ℝ) : singular f (a • d+b • y) := by
    intro z; have h := quadratic_expansion f d y d z a b 0
    simpa [sd z,sy z,cross z] using h
  by_contra bad
  let w := y-y j • d
  have nw : w≠0 := sub_ne_zero.mpr bad
  have wj : w j=0 := by simp [w,one]
  let ray (t : ℝ) := d+t • w
  have inj : Function.Injective ray := by
    intro a b eq
    have eq' : a • w=b • w := add_left_cancel eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,eq',sub_self] : (a-b) • w=0)).resolve_right nw)
  have land (t : ℝ) : Complex.ofRealHom ∘ ray t∈sectionSet ℂ f (slice j) := by
    apply (section_map _ _ _ _).mpr; apply (slice_mem f j _).mpr
    refine ⟨?_,by simp [ray,one,wj]⟩
    have eq : ray t=(1-t*y j) • d+t • y := by
      funext i; change d i+t*(y i-y j*d i)=(1-t*y j)*d i+t*y i; ring
    rw [eq]; exact line _ _
  have inc : Function.Injective (fun z : Vec 4 ℝ => Complex.ofRealHom ∘ z) :=
    fun _ _ eq => funext (fun i => Complex.ofReal_injective (congrFun eq i))
  exact (Set.infinite_of_injective_forall_mem (inc.comp inj) land) (finite_chart f irr iso j)

private theorem ordinary_of_finite (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ)
    (one : d j=1) (hz : cubic f castQ d=0) (pos : ∀ᶠ x in nhds d, 0≤cubic f castQ x)
    (fin : (sectionSet ℂ f (slice j)).Finite) :
    singular f d ∧ (∀ x, singular f x → x = x j • d) ∧
      ∀ x, x ∉ Submodule.span ℝ {d} → 0 < polar f castQ x d := by
  obtain ⟨S,hd,hs,hp⟩ := CubicSurfaceLocus.real_locus f hz pos
  have incl (x : Vec 4 ℝ) (hx : x ∈ S) : x=x j • d := by
    by_contra bad
    let w := x-x j • d
    have nw : w≠0 := sub_ne_zero.mpr bad
    have wj : w j=0 := by simp [w,one]
    let ray (t : ℝ) := d+t • w
    have inj : Function.Injective ray := by
      intro a b eq
      have eq' : a • w=b • w := add_left_cancel eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,eq',sub_self] : (a-b) • w=0)).resolve_right nw)
    have land (t : ℝ) : Complex.ofRealHom ∘ ray t ∈ sectionSet ℂ f (slice j) := by
      apply (section_map _ _ _ _).mpr
      exact (slice_mem f j _).mpr ⟨(hs _).mp (S.add_mem hd (S.smul_mem _ (S.sub_mem hx (S.smul_mem _ hd)))),
        by simp [ray,one,wj]⟩
    have inc : Function.Injective (fun z : Vec 4 ℝ => Complex.ofRealHom ∘ z) :=
      fun _ _ eq => funext (fun i => Complex.ofReal_injective (congrFun eq i))
    exact (Set.infinite_of_injective_forall_mem (inc.comp inj) land) fin
  refine ⟨(hs _).mp hd, fun x h => incl x ((hs _).mpr h),fun x hx => hp x (fun h => hx ?_)⟩
  exact Submodule.mem_span_singleton.mpr ⟨x j,(incl x h).symm⟩

/-- Finiteness of the complex chart suffices for algebraicity of each
normalized singular point, including points on a one-sided coordinate facet. -/
theorem finite_singular_field (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ)
    (one : d j=1) (sg : singular f d) (irr : Irreducible (leading f : Poly 4 ℂ))
    (isol : NoSingularPlane f ℂ) : Nonempty (NumberField (coordField d)) := by
  classical
  have fin := finite_chart f irr isol j
  have mem := (slice_mem f j d).mpr ⟨sg,one⟩
  have cx := (section_map Complex.ofRealHom f (slice j) d).mpr mem
  letI : FiniteDimensional ℚ (coordField d) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp
      (algebraic_of_finite f _ fin _ cx i))
  exact ⟨{}⟩

/-- For a normalized locally nonnegative real zero in the isolated branch, the
point generates a number field of degree one or three. The cubic case has one
real place, and its three conjugate vectors are linearly independent. -/
theorem isolated_field (f : Objective 4) (j : Fin 4) (d : Vec 4 ℝ)
    (one : d j=1) (hz : cubic f castQ d=0) (pos : ∀ᶠ x in nhds d, 0≤cubic f castQ x)
    (irr : Irreducible (leading f : Poly 4 ℂ)) (isol : NoSingularPlane f ℂ) :
    ∃ _ : NumberField (coordField d),
      (Module.finrank ℚ (coordField d)=1 ∨ Module.finrank ℚ (coordField d)=3) ∧
      InfinitePlace.nrRealPlaces (coordField d)=1 ∧
      LinearIndependent ℂ (fun φ : coordField d →+* ℂ => φ ∘ coord d) ∧
      (∀ x, x ∉ Submodule.span ℝ {d} → 0 < polar f castQ x d) := by
  classical
  have fin := finite_chart f irr isol j
  obtain ⟨sg,real,ordinary⟩ := ordinary_of_finite f j d one hz pos fin
  have mem := (slice_mem f j d).mpr ⟨sg,one⟩
  have cx := (section_map Complex.ofRealHom f (slice j) d).mpr mem
  letI : FiniteDimensional ℚ (coordField d) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp
      (algebraic_of_finite f _ fin _ cx i))
  letI : NumberField (coordField d) := {}
  have H (φ : coordField d →+* ℂ) := (slice_mem f j _).mp (lift_section f _ mem φ)
  have ind := independent f irr isol j _ (fun φ => (H φ).2) (embeddings_injective d) (fun φ => (H φ).1)
  have card := ind.fintype_card_le_finrank
  rw [Embeddings.card] at card
  have cap : Module.finrank ℚ (coordField d) ≤ 4 := by simpa [Vec] using card
  let F := coordField d
  let inc : F →+* ℂ := Complex.ofRealHom.comp (algebraMap F ℝ)
  have un (φ : F →+* ℂ) (h : ComplexEmbedding.IsReal φ) : φ=inc := by
    have hR := (slice_mem f j _).mp (lift_section f _ mem h.embedding)
    have eq := real _ hR.1
    rw [hR.2,one_smul] at eq
    apply embeddings_injective d
    funext i
    have val := congrArg (fun t : ℝ => (t:ℂ)) (congrFun eq i)
    simpa [inc,Function.comp_def] using val
  have ir : ComplexEmbedding.IsReal inc := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext t; simp [inc,ComplexEmbedding.conjugate_coe_eq]
  have r : InfinitePlace.nrRealPlaces F=1 := by
    rw [←InfinitePlace.card_real_embeddings]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨inc,ir⟩,fun ψ => Subtype.ext (un ψ.val ψ.property)⟩
  have count := InfinitePlace.card_add_two_mul_card_eq_rank F
  change Module.finrank ℚ F ≤ 4 at cap
  rw [r] at count
  refine ⟨inferInstance,?_,r,ind,ordinary⟩
  change Module.finrank ℚ F=1 ∨ Module.finrank ℚ F=3
  omega

end CubicSurfaceField

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSurfaceField.polar_cast,
    `CubicSurfaceField.cubic_cast,
    `CubicSurfaceField.mixed_cast,
    `CubicSurfaceField.map_singular,
    `CubicSurfaceField.algebraic_of_finite,
    `CubicSurfaceField.rational_of_unique,
    `CubicSurfaceField.finite_singular_field,
    `CubicSurfaceField.isolated_field]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
