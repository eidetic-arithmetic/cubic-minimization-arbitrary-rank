import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightEncode

/-! Strict recession directions for the actual system of integer walls. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip


variable {ι : Type} {n : ℕ}

def tangent (x : ι → ℤ) : Option ι → ℤ
  | none => 0
  | some i => x i

def strict (x : ι → ℤ) (L : Rows ι) : Prop :=
  ∀ a ∈ L, 0 < a.read (tangent x)

@[simp] theorem strict_append (x : ι → ℤ) (a b : Rows ι) :
    strict x (a++b) ↔ strict x a ∧ strict x b := by
  simp [strict, or_imp, forall_and]

@[simp] theorem strict_ge (x : ι → ℤ) (u : Linear ι) :
    strict x (ge u) ↔ 0 < u.read (tangent x) := by
  simp [strict, ge]

def interior (P : Input n) : Prop :=
  ∃ x : Vec n, ∀ w ∈ P.walls, 0 < ∑ i, w.normal i * x i

theorem interior_of_strict (P : Panel ι) (e : ι ≃ Fin n) (x : ι → ℤ)
    (h : strict x P.walls) : interior (P.emit e) := by
  let y : Vec n := fun i => x (e.symm i)
  refine ⟨y,?_⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have eq : (∑ i, (toWall v).normal i * y i) = v.read (tangent y) := by
    rw [← Text.read_coeff, Fintype.sum_option]
    simp [toWall,tangent]
  rw [eq]
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  rw [Text.read_rename]
  have et : (fun i => tangent y (i.map e)) = tangent x := by
    funext i
    cases i <;> simp [tangent,y]
  rw [et]
  exact h a ha

namespace Encoding

def direction (j : ℕ) : (m : ℕ) → Sites m → ℤ
  | 0 => fun _ => 1
  | m+1 => Sum.elim (fun _ => 9^(m+1))
      (Sum.elim (fun _ => dyad j*9^(m+1)) (direction j m))

variable {j m : ℕ} (x : ι → ℤ) (e : Sites m → ι)

theorem top_tangent (h : ∀ i, x (e i) = direction j m i) (k : Fin 3) :
    x (e (topSite m k)) = 9^m := by
  rw [h]
  cases m <;> rfl

theorem top_strict (h : ∀ i, x (e i) = direction j m i) :
    strict x (top j m e).pos ∧
      (top j m e).tx.read (tangent x) = 5*dyad j*9^m := by
  have hp := dyad_pos j
  simp only [top,Axes.offset,Axes.pos,strict_append,strict_ge,Axes.tx,lin,lit,
    Text.read_add,Text.read_times,Text.read_var,tangent,top_tangent x e h]
  refine ⟨⟨⟨by positivity,by positivity⟩,by positivity⟩,?_⟩
  ring

theorem old_strict (h : ∀ i, x (e i) = direction j m i) :
    0 < (old j m e).read (tangent x) := by
  have hp := dyad_pos j
  cases m with
  | zero =>
    rw [old,(top_strict x e h).2]
    positivity
  | succ m =>
    have h' (i : Sites m) : x (e (.inr (.inr i))) = direction j m i := h _
    rw [old,(top_strict x _ h').2]
    positivity

theorem walls_strict (h : ∀ i, x (e i) = direction j m i) :
    strict x (walls j m e) := by
  have hp := dyad_pos j
  induction m with
  | zero =>
    rw [walls,strict_append,strict_ge,Text.read_sub,(top_strict x e h).2]
    refine ⟨(top_strict x e h).1,?_⟩
    simp only [lit,Text.read_times,Text.read_var,tangent,mul_zero,sub_zero]
    positivity
  | succ m ih =>
    let f := fun i : Sites m => e (.inr (.inr i))
    let b := Axes.plain fun i => e (.inr (.inl i))
    have h' (i : Sites m) : x (f i) = direction j m i := h _
    have hy (i : Fin 3) : x (e (.inr (.inl i))) = dyad j*9^(m+1) := h _
    have hb : strict x b.pos ∧ b.ty.read (tangent x) = 5*dyad j*9^(m+1) := by
      simp only [b,Axes.plain,Axes.pos,strict_append,strict_ge,Axes.ty,lin,
        Text.read_add,Text.read_times,Text.read_var,tangent,hy]
      refine ⟨⟨⟨by positivity,by positivity⟩,by positivity⟩,?_⟩
      ring
    rw [walls,strict_append]
    refine ⟨ih f h',?_⟩
    change strict x (extra (top j (m+1) e) b (top j m f).tx (old j m f))
    simp only [extra,strict_append,strict_ge,Text.read_sub,Text.read_times,
      (top_strict x e h).2,(top_strict x f h').2,hb.2,sub_self,sub_zero]
    have ho := old_strict x f h'
    refine ⟨⟨⟨⟨(top_strict x e h).1,hb.1⟩,?_⟩,ho⟩,ho⟩
    rw [pow_succ]
    linarith only [show 0 < dyad j*9^m by positivity]

end Encoding

end CubicMin.Height
