import CubicOrthantReduction
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Instances.Real.Lemmas

/-! The real-ray transfer after Lemma 2.1 in the proof of Theorem 1.2. -/
namespace OrthantRayTransfer

open CubicPolyhedra RationalProjection IntegerMonoidCover CubicOrthantReduction
open OneRecessionDirection Filter
open scoped BigOperators

/-- Values below every real threshold; no attainment assumption. -/
def Unbounded {X : Type*} (f : X → ℝ) (D : X → Prop) : Prop :=
  ∀ b : ℝ, ∃ x, D x ∧ f x < b

theorem unbounded_union {X : Type*} (f : X → ℝ) (D E : X → Prop) :
    Unbounded f (fun x => D x ∨ E x) ↔ Unbounded f D ∨ Unbounded f E := by
  classical
  constructor
  · intro h
    by_contra hne
    have hd : ¬Unbounded f D := fun hu => hne (Or.inl hu)
    have he : ¬Unbounded f E := fun hu => hne (Or.inr hu)
    unfold Unbounded at hd he
    push_neg at hd he
    obtain ⟨b,hb⟩ := hd
    obtain ⟨c,hc⟩ := he
    obtain ⟨x,hx,hl⟩ := h (min b c)
    rcases hx with hx | hx
    · exact (not_lt_of_ge (hb x hx)) (hl.trans_le (min_le_left ..))
    · exact (not_lt_of_ge (hc x hx)) (hl.trans_le (min_le_right ..))
  · rintro (h|h) b
    · obtain ⟨x,hx,hl⟩ := h b; exact ⟨x,Or.inl hx,hl⟩
    · obtain ⟨x,hx,hl⟩ := h b; exact ⟨x,Or.inr hx,hl⟩

theorem unbounded_cells {n : ℕ} (f : Point n → ℝ) (cs : List (Cell n)) :
    Unbounded f (fun x => ∃ c∈cs,c.contains x) ↔
    ∃ c∈cs,Unbounded (fun w => f (param c.anchor c.rays w)) (fun _ => True) := by
  induction cs with
  | nil => simp [Unbounded]
  | cons c cs ih =>
    have h : Unbounded f c.contains ↔ Unbounded (fun w => f (param c.anchor c.rays w)) (fun _ => True) := by
      constructor
      · intro h b; obtain ⟨x,⟨w,rfl⟩,hl⟩ := h b; exact ⟨w,trivial,hl⟩
      · intro h b; obtain ⟨w,_,hl⟩ := h b; exact ⟨_,⟨w,rfl⟩,hl⟩
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [unbounded_union,h,ih]

theorem unbounded_iff_orthant {n : ℕ} (f : Point n → ℝ) (A : List (Inequality n)) :
    Unbounded f (fun x => inPoly A (rational x)) ↔
    ∃ c∈cover A,Unbounded (fun w => f (param c.anchor c.rays w)) (fun _ => True) := by
  simpa only [(cover_correct A).2] using (unbounded_cells f (cover A))

/-- Linear and affine parts of the cell map on real parameters. -/
noncomputable def linear {n : ℕ} (c : Cell n) (d : Fin c.rays.length → ℝ) : Fin n → ℝ :=
  ∑ j, d j • vectors c.rays j
noncomputable def affine {n : ℕ} (c : Cell n) (z : Fin c.rays.length → ℝ) : Fin n → ℝ :=
  realVec c.anchor + linear c z
def natVec {k : ℕ} (w : Fin k → ℕ) : Fin k → ℝ := fun j => w j

theorem affine_nat {n : ℕ} (c : Cell n) (w : Fin c.rays.length → ℕ) :
    affine c (natVec w) = realVec (param c.anchor c.rays w) := by
  ext i
  simp only [affine,linear,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vector_get,
    realVec,natVec,param_sum,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

theorem affine_ray {n : ℕ} (c : Cell n) (z d : Fin c.rays.length → ℝ) (t : ℝ) :
    affine c (z+t • d)=affine c z+t • linear c d := by
  ext i
  simp only [affine,linear,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,add_assoc]

theorem linear_ne_zero {n : ℕ} (c : Cell n) (hi : LinearIndependent ℝ (vectors c.rays))
    {d : Fin c.rays.length → ℝ} (hd : d≠0) : linear c d≠0 := by
  intro hz
  apply hd
  funext j
  apply (Fintype.linearIndependent_iffₛ.1 hi) d 0 _ j
  simpa [linear] using hz

theorem linear_algebraic {n : ℕ} (c : Cell n) {d : Fin c.rays.length → ℝ}
    (hd : ∀ j, IsAlgebraic ℚ (d j)) (i : Fin n) : IsAlgebraic ℚ (linear c d i) := by
  simp only [linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vector_get,realVec]
  apply (Subalgebra.mem_algebraicClosure ..).1
  apply Subalgebra.sum_mem
  intro j _
  exact (hd j).mul (isAlgebraic_int ..)

theorem linear_recession {n : ℕ} (A : List (Inequality n)) (c : Cell n) (hc : c∈cover A)
    {d : Fin c.rays.length → ℝ} (hd : ∀ j,0≤d j) : linear c d∈realRecession A := by
  intro r hr
  have hv (j : Fin c.rays.length) : ∑ i,(r.coeff i : ℝ)*(vectors c.rays j i) ≤ 0 := by
    obtain ⟨v,hm,he⟩ := vectors_mem c.rays j
    rw [he]
    exact ((cover_correct A).1 c hc).2.1 v hm r hr
  simp only [linear,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro j _
  have hh := mul_nonpos_of_nonneg_of_nonpos (hd j) (hv j)
  rw [Finset.mul_sum] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The H-inequalities as subsets of real ambient space. -/
def RealFeasible {n : ℕ} (A : List (Inequality n)) (x : Fin n → ℝ) : Prop :=
  ∀ r∈A, ∑ i, (r.coeff i : ℝ)*x i ≤ (r.rhs : ℝ)

theorem feasible_ray {n : ℕ} (A : List (Inequality n)) {a : Point n} (ha : inPoly A (rational a))
    {v : Fin n → ℝ} (hv : v∈realRecession A) {t : ℝ} (ht : 0≤t) :
    RealFeasible A (realVec a+t • v) := by
  intro r hr
  have hh := ha r hr
  change (∑ i, r.coeff i * (a i : ℚ)) ≤ r.rhs at hh
  have hh' : (∑ i, (r.coeff i : ℝ) * (a i : ℝ)) ≤ (r.rhs : ℝ) := by exact_mod_cast hh
  have hd := mul_nonpos_of_nonneg_of_nonpos ht (hv r hr)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,realVec,mul_add,Finset.sum_add_distrib]
  apply le_trans (add_le_of_nonpos_right ?_) hh'
  rw [Finset.mul_sum] at hd
  convert hd using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- From an algebraic descending real ray in the parameter orthant,
produce the feasible integral base and nonzero algebraic recession direction
of a descending real ray on the original polyhedron. -/
theorem lift_descending_ray {n : ℕ} (A : List (Inequality n)) (c : Cell n) (hc : c∈cover A)
    (F : (Fin n → ℝ) → ℝ) (w : Fin c.rays.length → ℕ) (d : Fin c.rays.length → ℝ)
    (hn : d ≠ 0) (hp : ∀ j,0≤d j) (ha : ∀ j,IsAlgebraic ℚ (d j))
    (h : Tendsto (fun t : ℝ => F (affine c (natVec w+t • d))) atTop atBot) :
    let a := param c.anchor c.rays w
    let v := linear c d
    inPoly A (rational a) ∧ v ≠ 0 ∧ v ∈ realRecession A ∧
    (∀ i,IsAlgebraic ℚ (v i)) ∧ (∀ t : ℝ,0≤t → RealFeasible A (realVec a+t • v)) ∧
    Tendsto (fun t : ℝ => F (realVec a+t • v)) atTop atBot := by
  dsimp only
  have hb := ((cover_correct A).2 _).2 ⟨c,hc,w,rfl⟩
  have hv := linear_recession A c hc hp
  exact ⟨hb,linear_ne_zero c ((cover_correct A).1 c hc).2.2.1 hn,hv,linear_algebraic c ha,
    fun _ ht => feasible_ray A hb hv ht,by simpa only [affine_ray,affine_nat] using h⟩

/-- Substitution is performed over the original coefficient ring. In particular
real algebraic coefficients need not be enlarged to a larger field. -/
noncomputable def coordinate (K : Type*) [CommRing K] {n : ℕ} (c : Cell n) (i : Fin n) :
    MvPolynomial (Fin c.rays.length) K :=
  MvPolynomial.C (c.anchor i : K) +
    ∑ j, MvPolynomial.C ((c.rays.get j) i : K) * MvPolynomial.X j

noncomputable def substitute {K : Type*} [CommRing K] {n : ℕ} (c : Cell n)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin c.rays.length) K :=
  MvPolynomial.bind₁ (coordinate K c) p

theorem eval_coordinate {K : Type*} [CommRing K] (e : K →+* ℝ) {n : ℕ} (c : Cell n)
    (z : Fin c.rays.length → ℝ) (i : Fin n) :
    MvPolynomial.eval₂Hom e z (coordinate K c i) = affine c z i := by
  simp only [coordinate,map_add,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X,
    map_intCast,affine,linear,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    realVec,vector_get]
  simp [realVec,mul_comm]

theorem eval_substitute {K : Type*} [CommRing K] (e : K →+* ℝ) {n : ℕ} (c : Cell n)
    (p : MvPolynomial (Fin n) K) (z : Fin c.rays.length → ℝ) :
    MvPolynomial.eval₂Hom e z (substitute c p) = MvPolynomial.eval₂Hom e (affine c z) p := by
  simp only [substitute,MvPolynomial.eval₂Hom_bind₁,eval_coordinate]

theorem totalDegree_coordinate {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (c : Cell n) (i : Fin n) : (coordinate K c i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add ..).trans
  apply max_le (by simp only [MvPolynomial.totalDegree_C,Nat.zero_le])
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_mul ..).trans (by simp only [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add,le_refl])

theorem totalDegree_substitute {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (c : Cell n) (p : MvPolynomial (Fin n) K) : (substitute c p).totalDegree ≤ p.totalDegree := by
  classical
  unfold substitute
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.bind₁_monomial]
  apply (MvPolynomial.totalDegree_mul ..).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact (MvPolynomial.totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (totalDegree_coordinate c i)).trans (by simp))

theorem polynomial_unbounded_iff {K : Type*} [CommRing K] (e : K →+* ℝ) {n : ℕ}
    (A : List (Inequality n)) (p : MvPolynomial (Fin n) K) :
    Unbounded (fun x => MvPolynomial.eval₂Hom e (realVec x) p) (fun x => inPoly A (rational x)) ↔
    ∃ c∈cover A,Unbounded (fun w => MvPolynomial.eval₂Hom e (natVec w) (substitute c p)) (fun _ => True) := by
  simpa only [eval_substitute,affine_nat] using
    (unbounded_iff_orthant (fun x => MvPolynomial.eval₂Hom e (realVec x) p) A)

/-- The ray certificate survives substitution of the actual input polynomial
over any real coefficient field. The result covers arbitrary degree. -/
theorem lift_polynomial_ray {K : Type*} [Field K] (e : K →+* ℝ) {n : ℕ}
    (A : List (Inequality n)) (c : Cell n) (hc : c∈cover A) (p : MvPolynomial (Fin n) K)
    (w : Fin c.rays.length → ℕ) (d : Fin c.rays.length → ℝ)
    (hn : d≠0) (hp : ∀ j,0≤d j) (ha : ∀ j,IsAlgebraic ℚ (d j))
    (h : Tendsto (fun t : ℝ => MvPolynomial.eval₂Hom e (natVec w+t • d) (substitute c p)) atTop atBot) :
    let a := param c.anchor c.rays w
    let v := linear c d
    inPoly A (rational a) ∧ v≠0 ∧ v∈realRecession A ∧
    (∀ i, IsAlgebraic ℚ (v i)) ∧ (∀ t : ℝ,0≤t → RealFeasible A (realVec a+t • v)) ∧
    Tendsto (fun t : ℝ => MvPolynomial.eval₂Hom e (realVec a+t • v) p) atTop atBot :=
  lift_descending_ray A c hc (fun x => MvPolynomial.eval₂Hom e x p) w d hn hp ha
    (by simpa only [eval_substitute] using h)

end OrthantRayTransfer
