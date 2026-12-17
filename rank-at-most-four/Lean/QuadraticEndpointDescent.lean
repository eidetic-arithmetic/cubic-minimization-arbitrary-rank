import OneRecessionDirection
import CriticalSpaces

/-! The mixed-sign, negative-curvature case of the quadratic integer test.
The two endpoints depend on the lattice data alone. The sublevel equivalences
hold for an arbitrary real quadratic form with arbitrary affine terms. -/
namespace QuadraticEndpointDescent

open CubicPolyhedra

def Orthant {n : ℕ} (x : Point n) : Prop := ∀ i, 0 ≤ x i
instance {n : ℕ} (x : Point n) : Decidable (Orthant x) :=
  inferInstanceAs (Decidable (∀ i, 0 ≤ x i))

def radius {n : ℕ} (x : Point n) : ℕ := ∑ i, (x i).natAbs
def lastStep {n : ℕ} (x v : Point n) : ℕ :=
  Nat.findGreatest (fun k : ℕ => Orthant (line x v k)) (radius x)
def endpoint {n : ℕ} (x v : Point n) := line x v (lastStep x v)

/-- If the forward line stays in the orthant at step k, a negative component
bounds k by the initial coordinate there. -/
theorem step_bound {n : ℕ} {x v : Point n} {k : ℕ} (hv : ∃ i, v i < 0)
    (hk : Orthant (line x v k)) : k ≤ radius x := by
  obtain ⟨i,hi⟩ := hv
  have h := hk i
  change 0 ≤ x i + (k:ℤ)*v i at h
  have ht := mul_le_mul_of_nonneg_left (show v i ≤ -1 by omega) (Int.natCast_nonneg k)
  have hki : k ≤ (x i).natAbs := by simp only [mul_neg_one] at ht; omega
  exact hki.trans (Finset.single_le_sum (f := fun j => (x j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The next lattice step is infeasible, and this endpoint lies in a
coordinate slice of width strictly smaller than the absolute step there. -/
theorem endpoint_spec {n : ℕ} {x v : Point n} (hx : Orthant x) (hv : ∃ i, v i < 0) :
    Orthant (endpoint x v) ∧ ∃ i, endpoint x v i < |v i| := by
  have hzero : Orthant (line x v (0:ℕ)) := by simpa [Orthant,line] using hx
  have hg : Orthant (endpoint x v) := Nat.findGreatest_spec (P := fun k : ℕ => Orthant (line x v k)) (Nat.zero_le (radius x)) hzero
  have hn : ¬ Orthant (line x v ((lastStep x v + 1:ℕ):ℤ)) := by
    intro h
    exact (Nat.findGreatest_is_greatest (Nat.lt_succ_self (lastStep x v)) (step_bound hv h)) h
  refine ⟨hg,?_⟩
  unfold Orthant at hn
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_⟩
  have hl := hg i
  change 0 ≤ x i + (lastStep x v:ℤ)*v i at hl
  change x i + ((lastStep x v+1:ℕ):ℤ)*v i < 0 at hi
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hi
  change x i + (lastStep x v:ℤ)*v i < |v i|
  exact lt_of_lt_of_le (by linarith : x i + (lastStep x v:ℤ)*v i < -v i) (neg_le_abs _)

def realPoint {n : ℕ} (x : Point n) : Fin n → ℝ := fun i => x i

structure Objective (n : ℕ) where
  quadratic : QuadraticForm ℝ (Fin n → ℝ)
  linear : (Fin n → ℝ) →ₗ[ℝ] ℝ
  constant : ℝ

noncomputable def Objective.eval {n : ℕ} (f : Objective n) (x : Point n) : ℝ :=
  f.quadratic (realPoint x) + f.linear (realPoint x) + f.constant

noncomputable def Objective.slope {n : ℕ} (f : Objective n) (x v : Point n) : ℝ :=
  QuadraticMap.polar f.quadratic (realPoint x) (realPoint v) + f.linear (realPoint v)

/-- The actual quadratic form restricts to the univariate quadratic used
in the original critical-spaces inequalities. -/
theorem eval_line {n : ℕ} (f : Objective n) (x v : Point n) (t : ℤ) :
    f.eval (line x v t) = CriticalSpaces.quad (f.quadratic (realPoint v))
      (f.slope x v) (f.eval x) t := by
  have hr : realPoint (line x v t) = realPoint x + (t:ℝ) • realPoint v := by
    ext i; simp [realPoint,line]
  unfold Objective.eval Objective.slope CriticalSpaces.quad
  rw [hr,QuadraticMap.map_add (⇑f.quadratic),QuadraticMap.map_smul,QuadraticMap.polar_smul_right,
    map_add,map_smul]
  simp only [smul_eq_mul]
  ring

/-- Coordinates of both candidates are computable even for noncomputable
real coefficients; deciding which one to retain only uses comparison. -/
theorem one_endpoint_le {n : ℕ} (f : Objective n) (x v : Point n)
    (h : f.quadratic (realPoint v) ≤ 0) :
    f.eval (endpoint x v) ≤ f.eval x ∨ f.eval (endpoint x (-v)) ≤ f.eval x := by
  have upper (t : ℤ) (ht : f.slope x v*(t:ℝ) ≤ 0) :
      f.eval (line x v t) ≤ f.eval x := by
    rw [eval_line]; unfold CriticalSpaces.quad
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (t:ℝ))
    linarith
  by_cases hs : f.slope x v ≤ 0
  · left; exact upper _ (mul_nonpos_of_nonpos_of_nonneg hs (by positivity))
  · right
    have he : endpoint x (-v) = line x v (-(lastStep x (-v):ℤ)) := by
      ext i; simp [endpoint,line]
    rw [he]
    apply upper
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hs)
    simp

/-- The integer sublevel question reduces to finitely many proper coordinate
slices for any downward closed comparison, in particular < and ≤. -/
theorem sublevel_iff {n : ℕ} (f : Objective n) (v : Point n)
    (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0) (hq : f.quadratic (realPoint v) ≤ 0)
    (P : ℝ → Prop) (down : ∀ {a b}, a ≤ b → P b → P a) :
    (∃ x : Point n, Orthant x ∧ P (f.eval x)) ↔
    ∃ i : Fin n, ∃ s : Fin (v i).natAbs, ∃ x : Point n,
        Orthant x ∧ x i = (s.val:ℤ) ∧ P (f.eval x) := by
  constructor
  · rintro ⟨x,hx,hP⟩
    have emit (y : Point n) (hy : Orthant y) (hs : ∃ i, y i < |v i|) (hle : f.eval y ≤ f.eval x) :
        ∃ i : Fin n, ∃ s : Fin (v i).natAbs, ∃ z : Point n,
           Orthant z ∧ z i = (s.val:ℤ) ∧ P (f.eval z) := by
      obtain ⟨i,hi⟩ := hs
      have he := Int.toNat_of_nonneg (hy i)
      have ht : (y i).toNat < (v i).natAbs := by
        rw [← Int.natCast_natAbs,← he] at hi; exact_mod_cast hi
      exact ⟨i,⟨_,ht⟩,y,hy,he.symm,down hle hP⟩
    rcases one_endpoint_le f x v hq with hf|hb
    · obtain ⟨hy,hi⟩ := endpoint_spec hx hneg
      exact emit _ hy hi hf
    · have hn : ∃ i, (-v) i < 0 := by simpa using hpos
      obtain ⟨hy,hi⟩ := endpoint_spec hx hn
      exact emit _ hy (by simpa using hi) hb
  · rintro ⟨_,_,x,hx,_,hp⟩; exact ⟨x,hx,hp⟩

/-- On each slice only n coordinates remain quantified. Inserting the
chosen level recovers a witness in the original n+1 coordinates. -/
theorem sublevel_lower_dimension {n : ℕ} (f : Objective (n+1)) (v : Point (n+1))
    (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0) (hq : f.quadratic (realPoint v) ≤ 0)
    (P : ℝ → Prop) (down : ∀ {a b}, a ≤ b → P b → P a) :
    (∃ x : Point (n+1), Orthant x ∧ P (f.eval x)) ↔
      ∃ i : Fin (n+1), ∃ s : Fin (v i).natAbs, ∃ y : Point n,
        Orthant y ∧ P (f.eval (i.insertNth (s.val:ℤ) y)) := by
  rw [sublevel_iff f v hpos hneg hq P down]
  constructor
  · rintro ⟨i,s,x,hx,he,hp⟩
    refine ⟨i,s,i.removeNth x,fun j => hx (i.succAbove j),?_⟩
    rwa [Fin.insertNth_eq_iff.mpr ⟨he.symm,rfl⟩]
  · rintro ⟨i,s,y,hy,hp⟩
    refine ⟨i,s,i.insertNth (s.val:ℤ) y,?_,Fin.insertNth_apply_same ..,hp⟩
    intro j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp
    · simpa using hy k

/-- A nonnegative integral direction of strictly negative curvature gives
arbitrarily negative values on a single lattice ray from each feasible point. -/
theorem unbounded_ray {n : ℕ} (f : Objective n) (x v : Point n)
    (hx : Orthant x) (hv : Orthant v) (hq : f.quadratic (realPoint v) < 0) (B : ℝ) :
    ∃ k : ℕ, Orthant (line x v k) ∧ f.eval (line x v k) < B := by
  let a := f.quadratic (realPoint v)
  let b := f.slope x v
  let c := f.eval x
  have ha : 0 < -a := by simpa [a] using hq
  obtain ⟨m,hm⟩ := exists_nat_gt ((|b| + |c-B|+1)/(-a))
  let k := m+1
  have h1 : (1:ℝ) ≤ (k:ℝ) := by dsimp [k]; exact_mod_cast Nat.le_add_left 1 m
  have hk : (|b| + |c-B|+1)/(-a) < (k:ℝ) :=
    hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hprod := (div_lt_iff₀ ha).mp hk
  have hw : |c-B| < -(a*(k:ℝ)+b) := by nlinarith [le_abs_self b]
  have hw0 : 0 ≤ -(a*(k:ℝ)+b) := (abs_nonneg _).trans hw.le
  have hm' := mul_le_mul_of_nonneg_right h1 hw0
  refine ⟨k,fun i => add_nonneg (hx i) (mul_nonneg (Int.natCast_nonneg k) (hv i)),?_⟩
  rw [eval_line]
  change a*((k:ℤ):ℝ)^2+b*((k:ℤ):ℝ)+c < B
  push_cast
  nlinarith [le_abs_self (c-B)]

/-- Finite-dimensional quadratic forms are continuous, including forms with
arbitrary real coefficients in the original coordinates. -/
theorem quadratic_continuous {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) :
    Continuous (fun x => Q x) := by
  have form : (fun x => Q x) =
      (fun x : Fin n → ℝ => ∑ i, ∑ j, x i*(x j*Q.toMatrix' i j)) := by
    funext x
    calc
      Q x = Q.associated x x := (Q.associated_eq_self_apply ℝ x).symm
      _ = Matrix.toLinearMap₂' ℝ Q.toMatrix' x x := by
        rw [QuadraticMap.toMatrix', Matrix.toLinearMap₂'_toMatrix']
      _ = _ := by simp only [Matrix.toLinearMap₂'_apply, smul_eq_mul]
  rw [form]
  fun_prop

/-- The negative-direction search in Lemma 2.2 has an integral witness
whenever the real quadratic form is not positive semidefinite. -/
theorem integral_negative_iff {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) :
    (∃ x : Fin n → ℝ, Q x < 0) ↔ ∃ v : Point n, Q (realPoint v) < 0 := by
  constructor
  · rintro ⟨x,hx⟩
    let castVec := fun (q : Fin n → ℚ) (i : Fin n) => (q i:ℝ)
    have hd : DenseRange castVec :=
      DenseRange.piMap (fun (_ : Fin n) => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
    let U := {z : Fin n → ℝ | Q z < 0}
    have ho : IsOpen U := isOpen_lt (quadratic_continuous Q) continuous_const
    obtain ⟨q,hq⟩ := hd.exists_mem_open ho ⟨x,hx⟩
    change Q (castVec q) < 0 at hq
    let D := OneRecessionDirection.denominator q
    have hp : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
    have hreal : 0 < (D:ℝ) := by exact_mod_cast hp
    have he : realPoint (OneRecessionDirection.integral q) = (D:ℝ) • castVec q := by
      funext i
      change ((OneRecessionDirection.integral q i:ℤ):ℝ)=(D:ℝ)*(q i:ℝ)
      rw [mul_comm]
      exact_mod_cast OneRecessionDirection.integral_eq q i
    refine ⟨OneRecessionDirection.integral q,?_⟩
    rw [he,QuadraticMap.map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (mul_pos hreal hreal) hq
  · rintro ⟨v,hv⟩; exact ⟨realPoint v,hv⟩

/-- Insert a zero coordinate as a real linear map. -/
def insertZero {n : ℕ} (i : Fin (n+1)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun y := i.insertNth 0 y
  map_add' y z := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp
  map_smul' r y := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp

/-- Polynomial coefficients of the restriction to a fixed coordinate. -/
noncomputable def Objective.slice {n : ℕ} (f : Objective (n+1))
    (i : Fin (n+1)) (s : ℤ) : Objective n :=
  let a : Fin (n+1) → ℝ := i.insertNth (s:ℝ) 0
  let E := insertZero i
  ⟨f.quadratic.comp E, (f.quadratic.polarBilin a + f.linear).comp E,
    f.quadratic a + f.linear a + f.constant⟩

theorem eval_slice {n : ℕ} (f : Objective (n+1)) (i : Fin (n+1)) (s : ℤ) (y : Point n) :
    (f.slice i s).eval y = f.eval (i.insertNth s y) := by
  let a : Fin (n+1) → ℝ := i.insertNth (s:ℝ) 0
  have he : realPoint (i.insertNth s y) = a + insertZero i (realPoint y) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [a,insertZero,realPoint]
  unfold Objective.eval
  rw [he,QuadraticMap.map_add (⇑f.quadratic),map_add]
  simp only [Objective.slice,QuadraticMap.comp_apply,LinearMap.comp_apply,LinearMap.add_apply,
    QuadraticMap.polarBilin_apply_apply]
  dsimp only [a]
  ring

/-- Both sides use the same type of quadratic objective. Recursing on the
finite family on the right reduces the dimension by one in every branch. -/
theorem sublevel_slices {n : ℕ} (f : Objective (n+1)) (v : Point (n+1))
    (hpos : ∃ i, 0 < v i) (hneg : ∃ i, v i < 0) (hq : f.quadratic (realPoint v) ≤ 0)
    (P : ℝ → Prop) (down : ∀ {a b}, a ≤ b → P b → P a) :
    (∃ x : Point (n+1), Orthant x ∧ P (f.eval x)) ↔
      ∃ i : Fin (n+1), ∃ s : Fin (v i).natAbs, ∃ y : Point n,
        Orthant y ∧ P ((f.slice i s.val).eval y) := by
  simpa only [eval_slice] using sublevel_lower_dimension f v hpos hneg hq P down

end QuadraticEndpointDescent
