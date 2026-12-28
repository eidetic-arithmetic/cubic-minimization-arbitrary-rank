import Squares.Parabolic
import Squares.StaticPlan

/-! A nonzero rank-one form with drift gives a full integer plane
frame. After denominator clearing the four samples recover its graph. -/

namespace Squares.One.Search.Parabolic
open Columns Cubic Squares.One.Lattice
variable {I : Type}

def Valid (q : Cost I) (n : ℕ) (M : Columns (Var (Fin n)) I) :=
  Function.Bijective (act M) ∧ Fits (q.after (route M))

theorem frame {X Y : Charge I} {n : ℕ} (P : Plane X Y n) :
    ∃ M : Columns (Var (Fin n)) I, (∀ z, act M z = P.useFrame z) ∧
      Function.Bijective (act M) := by
  have z : P.useFrame 0 = 0 := by
    simp only [Plane.useFrame,Cubic.frame,Pi.zero_apply,zero_smul,zero_add]
    exact map_zero P.B
  have add (v w) : P.useFrame (v+w) = P.useFrame v + P.useFrame w := by
    rw [← add_zero (P.useFrame (v+w)),← z]
    exact frame_affine _ _ _ _ v w
  obtain ⟨M,eq⟩ := of_add P.useFrame add
  exact ⟨M,eq,(funext eq).symm ▸ P.bijective⟩

variable [Fintype I] [DecidableEq I]

theorem complete {Q : Guard I} (h : ¬Q.Static) (nz : ¬∀ z, Q.image z = 0)
    (hr : Module.finrank ℚ Q.A.range ≤ 1) :
    ∃ n M, Valid (compileGuard Q).num n M := by
  obtain ⟨X,hx⟩ := Guard.one_price hr
  have x : ∃ z, X z ≠ 0 := by
    obtain ⟨z,hz⟩ := not_forall.mp nz
    exact ⟨z,fun e => hz ((hx z).mp e)⟩
  obtain ⟨z,hz,hb⟩ := Guard.integer_drift h
  obtain ⟨n,⟨P⟩⟩ := Plane.exists_of (Y := Guard.restrict Q.b) x ⟨z,(hx z).mpr hz,hb⟩
  obtain ⟨M,eq,bij⟩ := frame P
  let α := Q.A (castGrid P.p) (castGrid P.p)
  let β := Guard.restrict Q.b P.p
  let δ := -Guard.restrict Q.b P.u
  have hα : 0 < α := by
    apply lt_of_le_of_ne (Q.psd _)
    intro e
    exact P.xp.ne ((hx _).mpr (Q.sym.null Q.psd e.symm))
  have hδ : 0 < δ := neg_pos.mpr P.yu
  let D : ℚ := (compileGuard Q).den
  have hd : 0 < D := by unfold D; exact_mod_cast (compileGuard Q).pos
  refine ⟨n,M,bij,fits _ (D*β) (D*Q.c) (mul_pos hd hα) (mul_pos hd hδ) ?_⟩
  intro v
  have e := Guard.square_value hx (P.prices v).1
  rw [(P.prices v).2] at e
  change ((compileGuard Q).num (act M v):ℚ) = _
  rw [compiled_num,eq,e]
  unfold α β δ D
  ring

theorem count (n : ℕ) : Fintype.card (Var (Fin n)) = n + 2 := by
  let e : Var (Fin n) ≃ Option (Option (Fin n)) :=
    { toFun := fun
        | .x => none
        | .t => some none
        | .free i => some (some i)
      invFun := fun
        | none => .x
        | some none => .t
        | some (some i) => .free i
      left_inv := by rintro (_|_|_) <;> rfl
      right_inv := by rintro (_|(_|_)) <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_option,Fintype.card_option,Fintype.card_fin]

end Squares.One.Search.Parabolic
