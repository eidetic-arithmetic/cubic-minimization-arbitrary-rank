import CubicScaledAlternative

/-! The integer time coordinate permits an exact shear back to
horizontal columns. At worst this doubles the comparison factor. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open ScaleRows
variable {ι τ : Type} [Fintype ι] [Fintype τ]

abbrev added (l : τ → Form (Option ι)) : τ ⊕ Option ι → Form (Option ι) :=
  Sum.elim l coord

omit [Fintype ι] [Fintype τ] in
theorem added_alg {l : τ → Form (Option ι)} (hl : ∀ i, AlgL (l i)) :
    ∀ i, AlgL (added l i) := by
  rintro (i|i)
  · exact hl i
  · exact fun _ hx => hx i

def cost (ι τ : Type) [Fintype ι] [Fintype τ] (m : ℕ) :=
  (2 * 2 ^ Fintype.card (τ ⊕ Option ι)) ^ m

theorem cost_pos (ι τ : Type) [Fintype ι] [Fintype τ] (m : ℕ) :
    1 ≤ cost ι τ m := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) _)) _)

def Good (l : τ → Form (Option ι)) (x : Space ι) (m : ℕ) : Prop :=
  ∃ P : Op ι, ZMap P ∧ Function.Injective P ∧
    ∀ i j, |l i (hor (P (unitV j)))|^m ≤
      cost ι τ m * gauge (aff x) * |l i (aff x)|^m

def shift (x : Space ι) : MapV (Option ι) ι :=
  spatial - (coord none).smulRight x

omit [Fintype ι] in
theorem shift_hor (x z : Space ι) : shift x (hor z) = z := by simp [shift]

omit [Fintype ι] in
theorem hor_shift (x : Space ι) (z : Space (Option ι)) :
    hor (shift x z) = z - z none • aff x := by
  funext i
  cases i with
  | none => simp
  | some i => rfl

theorem horizontal {l : τ → Form (Option ι)} {x : Space ι} {m : ℕ} {R : ℝ*}
    (hx : ZedV x) (he : R^m = gauge (aff x))
    (h : Spans (added l) (aff x) R) : Good l x m := by
  let p := fun v : Space ι => ZedV v ∧ ∀ i, |l i (hor v)|^m ≤
    cost ι τ m * gauge (aff x) * |l i (aff x)|^m
  suffices ∀ f : Form ι, f ≠ 0 → ∃ v, p v ∧ f v ≠ 0 by
    obtain ⟨u,hu,hi⟩ := select this
    exact ⟨_,zmap_emit (u := u) (fun j => (hu j).1),hi,
      fun i j => by rw [emit_unit];exact (hu j).2 i⟩
  intro f hf
  have hn : f.comp (shift x) ≠ 0 := by
    intro hn
    apply hf
    apply LinearMap.ext
    intro y
    simpa only [LinearMap.comp_apply,shift_hor,LinearMap.zero_apply] using
      DFunLike.congr_fun hn (hor y)
  obtain ⟨z,hz,hnz,hb⟩ := h _ hn
  refine ⟨shift x z,⟨fun i => (hz (some i)).sub ((hz none).mul (hx i)),fun i => ?_⟩,hnz⟩
  let D := C (τ ⊕ Option ι)
  have ht : |z none| ≤ D * R := by
    simpa only [added,Sum.elim_inr,coord_apply,aff_none,abs_one,mul_one] using
      hb (Sum.inr none)
  have hs : |l i z| ≤ D * R * |l i (aff x)| := hb (Sum.inl i)
  have hu : |l i (hor (shift x z))| ≤ 2*D * R * |l i (aff x)| := by
    rw [hor_shift,map_sub,map_smul,smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,mul_assoc (2:ℝ*) D, mul_assoc (2:ℝ*),two_mul]
    exact add_le_add hs (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  refine (pow_le_pow_left₀ (abs_nonneg _) hu m).trans ?_
  rw [mul_pow,mul_pow,he]
  simp [cost,D,C]

#print axioms horizontal
end CubicMin.Pivot
