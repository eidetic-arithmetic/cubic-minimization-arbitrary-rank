import Squares.Reindex

/-!
The global problem includes an arbitrary polynomial constant term.
Every winning branch bounds all costs from below and admits an integral
polynomial parametrization attaining that bound on a subprogression.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

structure Problem (I : Type) where
  H : Matrix I I ℤ[X]
  b : I → ℤ[X]
  c : ℤ[X]
  d : ℤ
  symm : ∀ i j, H i j = H j i
  pos : 0 < d

namespace Problem
variable {I : Type} [Fintype I] (Q : Problem I)

def val (x : ℤ) (z : I → ℤ) := cost Q.H Q.b Q.d x z + eval x Q.c

def Escapes :=
  ∃ a s : ℤ, 0 ≤ a ∧ 0 ≤ s ∧ ∃ v : I → ℤ[X],
    ∀ m, ∀ᶠ t in atTop, Q.val (a+s*t) (evalVec t v) < m

def Flat :=
  ∃ a s : ℤ, 0 ≤ a ∧ 0 ≤ s ∧ ∃ (v : I → ℤ[X]) (m : ℤ),
    Function.Injective (fun t : ℤ => (a+s*t,evalVec t v)) ∧
      ∀ t ≥ 0, Q.val (a+s*t) (evalVec t v) = m

def Above (m x : ℤ) := ∀ z, m < Q.val x z

def Branch (P a : ℤ) :=
  ∃ (g : ℤ[X]) (D : ℤ), 0 < D ∧
    (∀ y ≥ a, P ∣ y-a → ∀ z, eval y g ≤ D*Q.val y z) ∧
    ∃ s : ℤ, 0 < s ∧ ∃ v : I → ℤ[X], ∀ t ≥ 0,
      eval (a+s*t) g = D * Q.val (a+s*t) (evalVec t v)

theorem branches (h : Progressions Q.H Q.b Q.d) :
    ∃ P : ℤ, 0 < P ∧ ∀ᶠ a in atTop, Q.Branch P a := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨P,hP,h.mono ?_⟩
  rintro a ⟨F,hF⟩
  let g := F.score Q.H Q.b Q.d + C (F.d^2) * Q.c
  have hg (y : ℤ) : eval y g = eval y (F.score Q.H Q.b Q.d) + F.d^2 * eval y Q.c := by
    simp [g]
  have hd := pow_pos F.pos 2
  refine ⟨g,F.d^2,hd,?_,P*F.d,mul_pos hP F.pos,?_⟩
  · intro y hy he z
    obtain ⟨w,hw,_,e⟩ := hF y hy he
    rw [hg,← e,val,mul_add (F.d^2)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((optimal_iff _ _ Q.pos _ _).mp hw z) hd.le) _
  · obtain ⟨z,_,hz,_⟩ := hF a le_rfl (by simp)
    obtain ⟨v,hv⟩ := hz.reindex P
    refine ⟨v,fun t ht => ?_⟩
    obtain ⟨w,_,hw,e⟩ := hF (a+P*F.d*t) (le_add_of_nonneg_right
      (mul_nonneg (mul_pos hP F.pos).le ht)) (by simp [mul_assoc])
    rw [hg,← e,val,hv t w hw,mul_add (F.d^2)]

variable {Q} {a P : ℤ}

theorem Branch.behaviour (h : Q.Branch P a) (ha : 0 ≤ a) (hu : ¬Q.Escapes) :
    (∀ᶠ m in atBot, ∀ᶠ y in atTop, P ∣ y-a → Q.Above m y) ∧
      (Q.Flat ∨ ∀ m, ∀ᶠ y in atTop, P ∣ y-a → Q.Above m y) := by
  obtain ⟨g,D,hD,low,s,hs,v,att⟩ := h
  have lower (m : ℤ) (hm : ∀ᶠ y in atTop, D*m < eval y g) :
      ∀ᶠ y in atTop, P ∣ y-a → Q.Above m y := by
    filter_upwards [hm,eventually_ge_atTop a] with y hy hya
    intro he z
    exact (mul_lt_mul_iff_right₀ hD).mp (hy.trans_le (low y hya he z))
  rcases poly_alternatives g with drop | ⟨k,rfl⟩ | rise
  · apply False.elim
    apply hu
    refine ⟨a,s,ha,hs.le,v,fun m => ?_⟩
    filter_upwards [progress_increases a hs (drop (D*m)),eventually_ge_atTop 0] with t ht ht'
    rw [att t ht'] at ht
    exact (mul_lt_mul_iff_right₀ hD).mp ht
  · let m := Q.val (a+s*0) (evalVec 0 v)
    have e : k = D*m := by simpa only [eval_C] using att 0 le_rfl
    refine ⟨?_,Or.inl ⟨a,s,ha,hs.le,v,m,?_,?_⟩⟩
    · filter_upwards [eventually_lt_atBot m] with l hl
      exact lower l (Eventually.of_forall fun y => by
        rw [eval_C,e]; exact mul_lt_mul_of_pos_left hl hD)
    · intro t u he
      exact mul_left_cancel₀ hs.ne' (add_left_cancel (congrArg Prod.fst he))
    · intro t ht
      apply mul_left_cancel₀ hD.ne'
      rw [← att t ht,eval_C,e]
  · have h' := fun m => lower m (rise (D*m))
    exact ⟨Eventually.of_forall h',Or.inr h'⟩

end Problem
end Squares.One
