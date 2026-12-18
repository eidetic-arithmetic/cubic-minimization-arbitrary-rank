import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSlope
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightMass
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTower

/-! Lower bounds for full-rank problems in the optimizer's dense integer input format. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip Real


namespace Encoding

variable {m n : ℕ}

def data (j : ℕ) (e : Sites m → Fin n) : Input n :=
  Panel.emit ⟨walls j m e,cubic j m e⟩ (Equiv.refl _)

def size (j m : ℕ) : ℤ := (100+11*(2*(m:ℤ)+1))*(dyad j+1)^3

theorem data_size (j : ℕ) (e : Sites m → Fin n) :
    (data j e).walls.length = 4+9*m ∧ sized (data j e) (size j m) := by
  refine ⟨by rw [data,Panel.length_emit]; exact wall_count j m e,?_⟩
  have hp := dyad_pos j
  have hl : dyad j+1 ≤ (dyad j+1)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ dyad j+1 by omega)
      (show 1 ≤ 3 by decide)
  apply Panel.sized_emit
  · intro w hw
    have h := wall_mass j m e w hw
    unfold size
    linarith only [h,hl,
      show 0 ≤ 11*(2*(m:ℤ)+1)*(dyad j+1)^3 by positivity]
  · change (cubic j m e).mass ≤ size j m
    unfold size
    linarith only [cubic_mass j m e,show 0 ≤ (dyad j+1)^3 by positivity]

theorem data_interior (j : ℕ) (e : Sites m → Fin n) (he : Function.Injective e) :
    interior (data j e) :=
  interior_of_strict _ _ _ (walls_strict (Function.extend e (direction j m) 0) e
    (he.extend_apply _ _))

theorem data_iff (j : ℕ) (e : Sites m → Fin n) (x : Vec n) :
    (data j e).feasible x ↔ (decode m (fun i => x (e i))).rows j := by
  rw [data,Panel.feasible_emit]
  exact walls_eval x j m e

theorem data_num (j : ℕ) (e : Sites m → Fin n) (x : Vec n) :
    (data j e).numerator x = (decode m (fun i => x (e i))).value j := by
  rw [data,Panel.numerator_emit]
  exact cubic_eval x j m e

theorem opt (j : ℕ) (e : Sites m → Fin n) (he : Function.Injective e) :
    (∃ x, (data j e).best x) ∧
    ∀ x, (data j e).best x → (data j e).numerator x = 2*(m:ℤ)+1 := by
  obtain ⟨s,hr,hc,_⟩ := Stack.minimum j m
  let x := Function.extend e (pack s) 0
  have hd : decode m (fun i => x (e i)) = s := by
    simp only [x,he.extend_apply,decode_pack]
  have hx : (data j e).feasible x := by rw [data_iff,hd]; exact hr
  have h₁ : (data j e).numerator x = 2*(m:ℤ)+1 := by rw [data_num,hd,hc]
  have h₂ (y) (hy : (data j e).feasible y) :
      2*(m:ℤ)+1 ≤ (data j e).numerator y := by
    rw [data_num]
    exact Stack.price ((data_iff j e y).mp hy)
  refine ⟨⟨x,hx,fun y hy => ?_⟩,?_⟩
  · rw [Input.value_le,h₁]
    exact h₂ y hy
  · intro y hy
    exact le_antisymm (((data j e).value_le y x).mp (hy.2 _ hx) |>.trans_eq h₁) (h₂ _ hy.1)

theorem magnitude_site (x : Sites m → ℤ) :
    ∃ i, (decode m x).magnitude = |x i| := by
  have h : (decode m x).magnitude =
      max |x (topSite m 0)| |x (topSite m 2)| := by cases m <;> rfl
  rw [h]
  rcases le_total |x (topSite m 0)| |x (topSite m 2)| with h|h
  · exact ⟨_,max_eq_right h⟩
  · exact ⟨_,max_eq_left h⟩

end Encoding

open Encoding

/-- A uniform threshold in the input exponent, also valid with arbitrarily many
extra free variables. All rows admit one common strict recession direction. -/
theorem optimizer_lower :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ m n : ℕ, 6*m+3 ≤ n →
      ∃ P : Input n, P.walls.length = 4+9*m ∧ sized P (size j m) ∧ interior P ∧
        (∃ x, P.best x) ∧ ∀ x, P.best x → P.numerator x = 2*(m:ℤ)+1 ∧
          ∃ i, tower (m+1) (j*Stack.rate) ≤ log (2+|(x i:ℝ)|) := by
  obtain ⟨J,hJ⟩ := Stack.output
  refine ⟨J,fun j hj m n hm => ?_⟩
  let e := Fin.castLE hm ∘ siteEquiv m
  have he : Function.Injective e := (Fin.castLE_injective hm).comp (siteEquiv m).injective
  obtain ⟨hl,hs⟩ := data_size j e
  obtain ⟨hb,ho⟩ := opt j e he
  refine ⟨data j e,hl,hs,data_interior j e he,hb,fun x hx => ⟨ho x hx,?_⟩⟩
  have hr := (data_iff j e x).mp hx.1
  have hv := (data_num j e x).symm.trans (ho x hx)
  have h := hJ j hj m _ hr hv
  obtain ⟨i,hi⟩ := magnitude_site (m := m) (fun i => x (e i))
  rw [hi,Int.cast_abs] at h
  exact ⟨e i,h⟩

end CubicMin.Height
