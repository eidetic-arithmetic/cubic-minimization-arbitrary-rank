import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardCorrect

/-! Explicit output dimension, number of inequalities and bit bounds for the reduction. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Sphere

def numberOfVars (a g j : ℕ) :=
  a + (2 + g*49) + (g*31+1) * cells (j+1)

def numberOfRows (a g m j : ℕ) :=
  2 + a*2 + m + g*24 + (g*31+1) * walls (j+1)

def outputBits (g j b : ℕ) := b + (4 + 134*g) + 10*(j+2)^2

theorem scale_bits (g j b : ℕ) :
    2 + (g:ℤ)*72 + ((g:ℤ)*31+1)*(2*limit (j+1)) ≤ 2^outputBits g j b := by
  have h : (4 + 134*(g:ℤ)) ≤ 2^(b + (4 + 134*g)) := by
    have h₁ := Nat.lt_two_pow_self (n := b + (4 + 134*g))
    have h₂ : 4 + 134*g ≤ 2^(b+(4+134*g)) := by omega
    exact_mod_cast h₂
  calc
    _ ≤ (4+134*(g:ℤ))*limit (j+1) := by
      have he := limit_one (j+1)
      have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (g:ℤ))
      nlinarith
    _ ≤ 2^(b+(4+134*g))*limit (j+1) :=
      mul_le_mul_of_nonneg_right h (le_trans zero_le_one (limit_one _))
    _ = _ := (pow_add (2:ℤ) (b+(4+134*g)) (10*(j+2)^2)).symm

namespace Program

variable {A G : Type} (P : Program A G)

theorem depth_bound (l : Address G) : (P.req l).depth ≤ P.depth + 1 := by
  rcases l with _|⟨g,k⟩
  · exact Nat.le_succ _
  · exact (Gate.orders_size (loc g) ((P.gate g).map Sum.inl) sw P.depth k).1.le

theorem request_bound (l : Address G) : (P.req l).src.mass ≤ 4 ∧ (P.req l).dst.mass ≤ 6 := by
  rcases l with _|⟨g,k⟩
  · simp [req, lin]
  · exact (Gate.orders_size (loc g) ((P.gate g).map Sum.inl) sw P.depth k).2

variable [Fintype A] [Fintype G]

theorem card_name : Fintype.card (Name A G) =
    Fintype.card A + (2 + Fintype.card G * 49) := by
  simp only [Name, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Gate.card_site]

omit [Fintype A] in
theorem card_address : Fintype.card (Address G) = Fintype.card G*31+1 := by
  unfold Address
  rw [Fintype.card_option, Fintype.card_prod, Gate.card_order]

theorem outer_length : P.outer.walls.length =
    2 + Fintype.card A*2 + P.rows.length + Fintype.card G*24 := by
  have h (a : A) : (boxRows a : Rows (Name A G)).length = 2 := rfl
  simp [outer, List.length_append, every_length, h, firstRows, ge, Gate.rows_length]
  omega

theorem outer_mass : P.outer.cost.mass = 2 + (Fintype.card G:ℤ)*72 := by
  simp [outer, num, flat, Gate.mass_fee]

theorem outer_small {C : ℤ} (h : 4 ≤ C) (hr : small P.rows C) : small P.outer.walls C := by
  have he : small (P.rows.map (suspend (G := G))) C := by
    simpa [small, suspend] using hr
  simp only [outer, small_append, small_every]
  refine ⟨⟨⟨?_,fun a => ?_⟩,he⟩,fun i => Gate.small_rows _ h⟩
  · simp [firstRows, lin, lit]
    omega
  · simp [boxRows, lin]
    omega

variable {n : ℕ} (e : P.Vars ≃ Fin n)

include e in
theorem dimension : n ≤ numberOfVars (Fintype.card A) (Fintype.card G) P.depth := by
  have h := P.network.names_bound P.depth_bound
  have he : Fintype.card P.network.Names = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [he, card_name, card_address] at h
  exact h

theorem row_bound : (P.output e).walls.length ≤
    numberOfRows (Fintype.card A) (Fintype.card G) P.rows.length P.depth := by
  have h := P.network.panel_length P.depth_bound
  change P.panel.walls.length ≤ P.outer.walls.length + _ at h
  rw [P.outer_length, card_address] at h
  rw [output, Panel.length_emit]
  exact h

theorem panel_small {C : ℤ} (hc : 8 ≤ C) (hr : small P.rows C) : small P.panel.walls C := by
  apply P.network.panel_small (C := C) (by omega) (P.outer_small (by omega) hr)
  intro k
  change (P.req k).src.mass + 2 ≤ C ∧ (P.req k).dst.mass + 2 ≤ C
  have := P.request_bound k
  omega

theorem bit_bound {b : ℕ} (h : small P.rows (2^b)) :
    sized (P.output e) (2^outputBits (Fintype.card G) P.depth b) := by
  apply Panel.sized_emit
  · let C : ℤ := 2^outputBits (Fintype.card G) P.depth b
    have hc : 8 ≤ C := by
      have he : 3 ≤ outputBits (Fintype.card G) P.depth b := by unfold outputBits; omega
      exact le_trans (by decide : (8:ℤ) ≤ 2^3) (pow_le_pow_right₀ (by decide) he)
    have hr : small P.rows C := by
      intro a ha
      exact (h _ ha).trans (pow_le_pow_right₀ (by decide) (by unfold outputBits; omega))
    exact P.panel_small hc hr
  · have hm := P.network.panel_mass P.depth_bound
    change P.panel.cost.mass ≤ P.outer.cost.mass + _ at hm
    rw [P.outer_mass, card_address, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hm
    exact hm.trans (scale_bits _ _ b)

end Program

end CubicMin.Hard
