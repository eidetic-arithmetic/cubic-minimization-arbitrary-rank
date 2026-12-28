import Squares.Pencil
import Squares.HeightBound

/-!
A lower bound on a translated grid implies nonnegative diagonals and then
a uniform rational lower bound with the trace correction. This works on
individual columns even before boundedness of the whole epigraph is known.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

variable {I : Type} [Fintype I]

def castGrid (z : I → ℤ) : I → ℚ := fun i => (z i : ℚ)

variable [DecidableEq I]

theorem relax_grid {f : (I → ℚ) → ℚ} {d : I → ℚ} (hf : Axis f d) (p : I → ℚ)
    {m : ℚ} (h : ∀ z : I → ℤ, m ≤ f (p + castGrid z)) (v : I → ℚ) :
    m ≤ f v + (∑ i, d i)/4 := by
  have hd (i : I) : 0 ≤ d i := by
    obtain ⟨b,hb⟩ := hf p i
    apply second_sign (b := b) (c := f p - m)
    apply Eventually.of_forall
    intro t
    have e : p + castGrid (fun j => if j = i then t else 0) = step p i t := by
      funext j
      by_cases hj : j = i <;> simp [castGrid,step,delta,hj]
    have ht := h (fun j => if j = i then t else 0)
    rw [e,hb] at ht
    linarith only [ht]
  exact sub_le_iff_le_add.mp (endpoint_bound hf hd p h v)

namespace Pencil
variable (P : Pencil (I → ℚ))

def tr (A : Form (I → ℚ)) := ∑ i, A (delta i) (delta i)

def margin (x : ℤ) (t : ℚ) := (tr P.A*t + tr P.B + (x : ℚ)*tr P.D)/4

def Grid (F : Sheet I) (d : Price (I → ℚ)) (e : I → ℚ) : Prop :=
  ∀ (x t : ℤ) z, P.raw d x t ((t : ℚ) • e + castGrid z) = (F.val (x,t) z : ℚ)

def Lower (R : Sheet.Region) (d : Price (I → ℚ)) :=
  ∃ m : ℚ, ∀ x t : ℤ, (x,t) ∈ R → ∀ v, m ≤ P.raw d x t v + P.margin x t

omit [Fintype I] in
theorem axis (d : Price (I → ℚ)) (x : ℤ) (t : ℚ) :
    Axis (P.raw d x t) (fun i => P.H x t (delta i) (delta i)) := by
  intro v i
  refine ⟨2*(P.H x t v (delta i) + P.price d x t (delta i)),?_⟩
  intro r
  have e : step v i r = v + r • delta i := rfl
  simp only [e,raw,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,P.sym x t (delta i) v]
  ring

theorem sum_diag (x : ℤ) (t : ℚ) :
    (∑ i, P.H x t (delta i) (delta i))/4 = P.margin x t := by
  simp only [margin,tr,H,base,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable {P} {F : Sheet I} {d : Price (I → ℚ)} {e : I → ℚ}

theorem Grid.lower (g : P.Grid F d e) {R : Sheet.Region} (h : F.Bounded R) : P.Lower R d := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun x t ht v => ?_⟩
  rw [← P.sum_diag]
  apply relax_grid (P.axis d x t) ((t : ℚ) • e)
  intro z
  rw [g x t z]
  exact_mod_cast hm _ ht z

theorem Grid.graph (g : P.Grid F d e) {s : ℤ[X]} (he : ¬ F.Escapes (Sheet.epi s)) :
    P.Lower (Sheet.graph s) d :=
  g.lower ((F.regular_graph s).lower fun e => he (e.mono (by
    rintro ⟨x,t⟩ h
    exact le_of_eq (show t = eval x s from h).symm)))

theorem Grid.columns (g : P.Grid F d e) {s : ℤ[X]} (he : ¬ F.Escapes (Sheet.epi s))
    (x : ℤ) : P.Lower (Sheet.column s x) d :=
  g.lower ((F.regular_column s x).lower fun e => he (e.mono fun _ h => h.1))

omit [DecidableEq I] in
theorem Grid.shear (g : P.Grid F d 0) {p : I → ℚ} (hp : P.A p = d) :
    (P.shear p).Grid F 0 p := by
  intro x t z
  rw [← val,← P.shear_eq hp,add_sub_cancel_left]
  simpa using g x t z

end Pencil
end Squares.One
