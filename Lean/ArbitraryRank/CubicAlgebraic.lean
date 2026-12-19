import CubicIntegralFrame
import Mathlib.FieldTheory.AlgebraicClosure

/-! Algebraic coordinates for the forms used in the short basis theorem.
Their field sits inside the fixed standard copy of the reals. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

def stdField : Subfield ℝ* where
  carrier := {x | Std x}
  zero_mem' := Std.zero
  one_mem' := Std.one
  add_mem' := fun hx hy => Std.add hx hy
  mul_mem' := fun hx hy => Std.mul hx hy
  neg_mem' := fun hx => Std.neg hx
  inv_mem' := fun _ hx => Std.inv hx

def algField : Subfield ℝ* := stdField ⊓ (algebraicClosure ℚ ℝ*).toSubfield

def Alg (x : ℝ*) : Prop := x ∈ algField
variable {ι κ η : Type} {a b : ℝ*} {x y : Space ι} {l : Form ι} {P : MapV ι κ}

theorem alg_iff : Alg a ↔ Std a ∧ IsAlgebraic ℚ a := by
  change Std a ∧ a ∈ algebraicClosure ℚ ℝ* ↔ _
  rw [mem_algebraicClosure_iff]
theorem Alg.std (h : Alg a) : Std a := (alg_iff.mp h).1
theorem Alg.algebraic (h : Alg a) : IsAlgebraic ℚ a := (alg_iff.mp h).2
theorem Alg.zero : Alg 0 := algField.zero_mem
theorem Alg.one : Alg 1 := algField.one_mem
theorem Alg.add (h : Alg a) (h' : Alg b) : Alg (a+b) := algField.add_mem h h'
theorem Alg.sub (h : Alg a) (h' : Alg b) : Alg (a-b) := algField.sub_mem h h'
theorem Alg.neg (h : Alg a) : Alg (-a) := algField.neg_mem h
theorem Alg.mul (h : Alg a) (h' : Alg b) : Alg (a*b) := algField.mul_mem h h'
theorem Alg.inv (h : Alg a) : Alg a⁻¹ := algField.inv_mem h
theorem Alg.div (h : Alg a) (h' : Alg b) : Alg (a/b) := algField.div_mem h h'
theorem Alg.sum {σ : Type*} {s : Finset σ} {f : σ → ℝ*}
    (h : ∀ i ∈ s, Alg (f i)) : Alg (∑ i ∈ s, f i) := algField.sum_mem h
theorem RatVal.alg (h : RatVal a) : Alg a := by
  obtain ⟨q,rfl⟩ := h
  rw [← map_ratCast algField.subtype]
  exact (q : algField).property

def AlgV (x : Space ι) : Prop := ∀ i, Alg (x i)
def AlgL (l : Form ι) : Prop := ∀ ⦃x⦄, AlgV x → Alg (l x)
def AlgMap (P : MapV ι κ) : Prop := ∀ ⦃x⦄, AlgV x → AlgV (P x)

theorem AlgV.std (h : AlgV x) : StdV x := fun i => (h i).std
theorem AlgV.zero : AlgV (0 : Space ι) := fun _ => Alg.zero
theorem RatV.alg (h : RatV x) : AlgV x := fun i => (h i).alg
theorem AlgV.add (hx : AlgV x) (hy : AlgV y) : AlgV (x+y) := fun i => (hx i).add (hy i)
theorem AlgV.sub (hx : AlgV x) (hy : AlgV y) : AlgV (x-y) := fun i => (hx i).sub (hy i)
theorem AlgV.smul (hx : AlgV x) (ha : Alg a) : AlgV (a • x) := fun i => ha.mul (hx i)
theorem AlgV.sum {σ : Type*} {s : Finset σ} {v : σ → Space ι}
    (h : ∀ i ∈ s, AlgV (v i)) : AlgV (∑ i ∈ s, v i) := by
  intro j
  rw [Finset.sum_apply]
  exact Alg.sum fun i hi => h i hi j
theorem StdV.sum {σ : Type*} {s : Finset σ} {v : σ → Space ι}
    (h : ∀ i ∈ s, StdV (v i)) : StdV (∑ i ∈ s, v i) := by
  intro j
  rw [Finset.sum_apply]
  exact Std.sum fun i hi => h i hi j

theorem AlgMap.row (hp : AlgMap P) (j : κ) : AlgL ((coord j).comp P) :=
  fun _ hx => hp hx j
theorem AlgMap.comp {Q : MapV η ι} (hp : AlgMap P) (hq : AlgMap Q) : AlgMap (P.comp Q) :=
  fun _ hx => hp (hq hx)

variable [Fintype ι]

theorem unitV_alg (i : ι) : AlgV (unitV i) := (unitV_zed i).rat.alg
theorem AlgL.std (hl : AlgL l) : StdL l := by
  intro x hx
  rw [Form.expand]
  exact Std.sum fun i _ => (hx i).mul (hl (unitV_alg i)).std
theorem AlgMap.std (hp : AlgMap P) : StdMap P := fun _ hx j => (hp.row j).std hx
theorem RatL.alg (hl : RatL l) : AlgL l := by
  intro x hx
  rw [Form.expand]
  exact Alg.sum fun i _ => (hx i).mul (hl i).alg
theorem Marked.Rational.alg {f : Marked ι} (hf : f.Rational) {z : Space ι}
    (hx : AlgV x) (hy : AlgV y) (hz : AlgV z) : Alg (f.B x y z) := by
  rw [Trilin.expand]
  exact Alg.sum fun k _ => Alg.sum fun j _ => Alg.sum fun i _ =>
    (hz k).mul ((hy j).mul ((hx i).mul (hf.2 i j k).alg))

end CubicMin
