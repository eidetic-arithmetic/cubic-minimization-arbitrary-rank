import CubicPowerLift

/-! Integral characters are Laurent monomials. This supplies the
algebraic coefficients for both the real projections and all the
finite lattice tests in the sign procedure. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal ArchimedeanClass
variable {ι : Type} [Fintype ι] {l : Form ι} {x y : Space ι} {a : ℝ*} {M : Op ι}

def exponentiate (x : Space ι) : Space ι := fun i => exponential (x i)

omit [Fintype ι] in
theorem StdV.exponentiate (h : StdV x) : StdV (CubicMin.exponentiate x) :=
  fun i => (h i).exponential

omit [Fintype ι] in
theorem exists_log (hy : StdV y) (hp : ∀ i, 0 < y i) :
    ∃ x, StdV x ∧ exponentiate x = y := by
  let r := fun i => stdPart (y i)
  have he (i) : (r i : ℝ*) = y i := hy i
  refine ⟨fun i => ↑(Real.log (r i)),fun _ => Std.real _,funext fun i => ?_⟩
  have hr : 0 < r i := coe_pos.mp ((he i).symm ▸ hp i)
  exact (exponential_real _).trans (by rw [Real.exp_log hr,he])

theorem exponential_int (x : ℝ*) (n : ℤ) :
    exponential (x*n) = exponential x ^ n := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective x
  have ht := (Track.ofReal u).mul (Std.int n).track
  have hw := (Track.ofReal u).exponential
  have he : Track (fun j => exponential (u j) ^ n) (exponential (ofSeq u) ^ n) := by
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hw.pow k
    | negSucc k => simpa only [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast] using
        (hw.pow (k+1)).inv
  apply (ht.exponential.eq he).mpr
  refine Filter.Eventually.of_forall fun j => ?_
  rw [← show ((n:ℝ) : ℝ*) = n from map_intCast coeRingHom n,← coe_mul,
    exponential_real,exponential_real]
  have hh : Real.exp (u j * n) = Real.exp (u j) ^ n := by
    rw [← Real.exp_log (zpow_pos (Real.exp_pos (u j)) n),Real.log_zpow,Real.log_exp,mul_comm]
  rw [hh]
  exact map_zpow₀ coeRingHom _ _

theorem exponential_sum {κ : Type} (s : Finset κ) (f : κ → ℝ*) :
    exponential (∑ i ∈ s, f i) = ∏ i ∈ s, exponential (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exponential_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,exponential_add,ih]

def character (l : Form ι) (hl : IntL l) (y : Space ι) : ℝ* :=
  ∏ i, y i ^ (hl i).choose

theorem character_exp (hl : IntL l) (x : Space ι) :
    character l hl (exponentiate x) = exponential (l x) := by
  rw [character,Form.expand,exponential_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (exponential_int (x i) _).symm.trans
    (congrArg (fun r => exponential (x i * r)) (hl i).choose_spec.symm)

theorem Alg.zpow (ha : Alg a) (n : ℤ) : Alg (a^n) := algField.zpow_mem ha n

theorem Alg.prod {κ : Type} {s : Finset κ} {f : κ → ℝ*} (h : ∀ i ∈ s, Alg (f i)) :
    Alg (∏ i ∈ s, f i) := algField.prod_mem h

theorem alg_character (hl : IntL l) (hy : AlgV y) : Alg (character l hl y) :=
  Alg.prod fun i _ => (hy i).zpow _

theorem LogEntries.alg (h : LogEntries M) (hx : ZedV x) : AlgV (exponentiate (M x)) := by
  intro k
  rw [exponentiate,Elim.expand,exponential_sum]
  apply Alg.prod
  intro i _
  obtain ⟨r,hr,ha⟩ := h (k,i)
  obtain ⟨n,hn⟩ := hx i
  change Alg (exponential (x i * mat M (k,i)))
  rw [hn,hr,mul_comm,exponential_int,exponential_real]
  exact ha.zpow _

#print axioms LogEntries.alg
end CubicMin
