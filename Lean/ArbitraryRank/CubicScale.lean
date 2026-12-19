import CubicStandard
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A scale removes a coordinate exactly and keeps all previously vanished
coordinates zero. No asymptotic extraction after this step is needed. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Hyperreal

abbrev Space (ι : Type) := ι → ℝ*
abbrev Form (ι : Type) := Space ι →ₗ[ℝ*] ℝ*
abbrev Bilin (ι : Type) := Space ι →ₗ[ℝ*] Form ι
abbrev Trilin (ι : Type) := Space ι →ₗ[ℝ*] Bilin ι

variable {ι : Type} {x y a b : Space ι} {s t : ℝ*}

def LimV (x : Space ι) : Prop := ∀ i, Lim (x i)
def StdV (x : Space ι) : Prop := ∀ i, Std (x i)
def shV (x : Space ι) : Space ι := fun i => sh (x i)
def NearV (x a : Space ι) : Prop := ∀ i, Near (x i) (a i)
abbrev TinyV (x : Space ι) : Prop := NearV x 0
def StdL (l : Form ι) : Prop := ∀ ⦃a⦄, StdV a → Std (l a)
def StdB (B : Bilin ι) : Prop := ∀ ⦃a b⦄, StdV a → StdV b → Std (B a b)
def StdT (T : Trilin ι) : Prop := ∀ ⦃a b c⦄, StdV a → StdV b → StdV c → Std (T a b c)

theorem StdV.zero : StdV (0 : Space ι) := fun _ => Std.zero
theorem StdV.add (hx : StdV x) (hy : StdV y) : StdV (x + y) := fun i => (hx i).add (hy i)
theorem StdV.sub (hx : StdV x) (hy : StdV y) : StdV (x - y) := fun i => (hx i).sub (hy i)
theorem StdV.neg (hx : StdV x) : StdV (-x) := fun i => (hx i).neg
theorem StdV.smul (hx : StdV x) (hs : Std s) : StdV (s • x) := fun i => hs.mul (hx i)
theorem StdV.near (hx : StdV x) : NearV x x := fun i => (hx i).near
theorem StdV.lim (hx : StdV x) : LimV x := fun i => (hx i).lim
theorem LimV.near (hx : LimV x) : NearV x (shV x) := fun i => (hx i).near
theorem NearV.lim (hx : NearV x a) : LimV x := fun i => (hx i).lim
theorem NearV.std (hx : NearV x a) : StdV a := fun i => (hx i).std
theorem NearV.add (hx : NearV x a) (hy : NearV y b) : NearV (x + y) (a + b) :=
  fun i => (hx i).add (hy i)
theorem NearV.sub (hx : NearV x a) (hy : NearV y b) : NearV (x - y) (a - b) :=
  fun i => (hx i).sub (hy i)
theorem NearV.smul (hx : NearV x a) (hs : Near s t) : NearV (s • x) (t • a) :=
  fun i => hs.mul (hx i)
theorem NearV.tiny (hx : NearV x a) : TinyV (x - a) := fun i => (hx i).tiny

variable [Fintype ι]

def unitV (i : ι) : Space ι := Pi.basisFun ℝ* ι i

theorem unitV_std (i : ι) : StdV (unitV i) := by
  classical
  intro j
  simp only [unitV, Pi.basisFun_apply, Pi.single_apply]
  split
  · exact Std.one
  · exact Std.zero

theorem unitV_sum (x : Space ι) : ∑ i, x i • unitV i = x := by
  simpa [unitV] using (Pi.basisFun ℝ* ι).sum_repr x

theorem Form.expand (l : Form ι) (x : Space ι) :
    l x = ∑ i, x i * l (unitV i) := by
  conv_lhs => rw [← unitV_sum x]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem NearV.eval {f g : Form ι} (hx : NearV x a)
    (hfg : ∀ ⦃u⦄, StdV u → Near (f u) (g u)) : Near (f x) (g a) := by
  rw [Form.expand f x, Form.expand g a]
  exact Near.sum fun i _ => (hx i).mul (hfg (unitV_std i))

theorem StdL.eval {f : Form ι} (hf : StdL f) (hx : NearV x a) : Near (f x) (f a) :=
  hx.eval fun _ hu => (hf hu).near
theorem StdB.eval {f : Bilin ι} (hf : StdB f) (hx : NearV x a) (hy : NearV y b) :
    Near (f x y) (f a b) := by
  apply hy.eval
  intro u hu
  exact StdL.eval (f := f.flip u) (fun _ hv => hf hv hu) hx
theorem StdT.eval {f : Trilin ι} {z c : Space ι} (hf : StdT f)
    (hx : NearV x a) (hy : NearV y b) (hz : NearV z c) :
    Near (f x y z) (f a b c) := by
  apply hz.eval
  intro u hu
  apply hy.eval (f := (f x).flip u) (g := (f a).flip u)
  intro v hv
  exact StdL.eval (f := (f.flip v).flip u) (fun _ hw => hf hw hv hu) hx

theorem Form.eq_zero_of_std {l : Form ι} (h : ∀ ⦃u⦄, StdV u → l u = 0) :
    ∀ x, l x = 0 := by
  intro x
  rw [Form.expand]
  exact Finset.sum_eq_zero fun _ _ => by rw [h (unitV_std _), mul_zero]

def support (x : Space ι) : Finset ι := Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem mem_support {i : ι} : i ∈ support x ↔ x i ≠ 0 := by simp [support]

def Above (s : ℝ*) (x : Space ι) : Prop := Huge s ∧ TinyV (s⁻¹ • x)

theorem above_exists (x : Space ι) : ∃ s, Above s x := by
  let v := ∑ i, |x i|
  have h : 0 ≤ v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < v + 1 := by linarith
  have hw : Huge ω := huge_of_nonneg omega_pos.le (not_le_of_gt archimedeanClassMk_omega_neg)
  refine ⟨ω * (v + 1), hw.mono (le_mul_of_one_le_right hw.pos.le (by linarith)), ?_⟩
  intro i
  change Tiny ((ω * (v + 1))⁻¹ * x i)
  have hi : |x i| ≤ v := Finset.single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hi' : Lim (x i / (v + 1)) := by
    apply Lim.one.of_abs_le
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hi.trans (by linarith)
  convert hw.inv.zero_mul hi' using 1
  rw [mul_inv, div_eq_mul_inv]; ring

/-- The inductive resource is support, independent of the boundary faces. -/
structure Pivot (s : ℝ*) (x : Space ι) (r : ℝ*) (a : Space ι) : Prop where
  large : Huge r
  below : Huge (s / r)
  direction : NearV (r⁻¹ • x) a
  smaller : (support (x - r • a)).card < (support x).card

theorem Pivot.above {r : ℝ*} (h : Pivot s x r a) : Above r (x - r • a) := by
  refine ⟨h.large, ?_⟩
  rw [smul_sub, inv_smul_smul₀ h.large.pos.ne']
  exact h.direction.tiny

theorem pivot_exists (hs : Above s x) (hx : ¬LimV x) : ∃ r a, Pivot s x r a := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp hx
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨j, Finset.mem_univ _⟩
  let r := |x i|
  have hr : Huge r := huge_of_nonneg (abs_nonneg _) fun h =>
    hj (h.of_abs_le (hi j (Finset.mem_univ _)))
  have hp : 0 < r := hr.pos
  have hs' : Huge (s / r) := by
    apply Huge.of_inv (div_pos hs.1.pos hp)
    rw [inv_div, div_eq_inv_mul]
    have h : Tiny (s⁻¹ * x i) := hs.2 i
    rcases le_total 0 (x i) with he | he
    · rwa [show r = x i from abs_of_nonneg he]
    · rw [show r = -x i from abs_of_nonpos he, mul_neg]
      simpa using h.neg
  have hw : LimV (r⁻¹ • x) := by
    intro k
    apply Lim.one.of_abs_le
    change |r⁻¹ * x k| ≤ 1
    rw [← div_eq_inv_mul, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hi k (Finset.mem_univ _)
  let a := shV (r⁻¹ • x)
  refine ⟨r, a, hr, hs', hw.near, Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, ?_⟩)⟩
  · intro k hk
    rw [mem_support] at *
    intro he
    apply hk
    simp [a, shV, he, sh]
  · intro h
    have hx0 : x i ≠ 0 := abs_pos.mp hp
    have hstd : Std (r⁻¹ * x i) := by
      rcases le_total 0 (x i) with he | he
      · rw [show r = x i from abs_of_nonneg he, inv_mul_cancel₀ hx0]; exact Std.one
      · rw [show r = -x i from abs_of_nonpos he, inv_neg, neg_mul, inv_mul_cancel₀ hx0]
        exact Std.one.neg
    apply mem_support.mp (h (mem_support.mpr hx0))
    change x i - r * sh (r⁻¹ * x i) = 0
    rw [show sh (r⁻¹ * x i) = r⁻¹ * x i from hstd, mul_inv_cancel_left₀ hp.ne', sub_self]

#print axioms pivot_exists
end CubicMin
