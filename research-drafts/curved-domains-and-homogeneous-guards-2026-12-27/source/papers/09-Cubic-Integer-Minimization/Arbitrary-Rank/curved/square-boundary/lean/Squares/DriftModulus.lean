import Squares.IdentityTest

/-! With linear drift on the quadratic kernel an inequality is always
inhabited. For equality, emptiness is equivalent to one finite modular
obstruction. This direction uses no rank assumption. -/

namespace Squares.One.Search
open Set Guard
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Guard I}

theorem kernel_step {v : I → ℤ} (hv : Q.image v = 0) (z : I → ℤ) (k : ℤ) :
    let q := (compileGuard Q).num
    q (z+k • v) = q z + k * (q v - q 0) := by
  have e : castGrid (z+k • v) = castGrid z + (k:ℚ) • castGrid v := by
    funext i
    simp [castGrid]
  have e₀ : castGrid (0 : I → ℤ) = 0 := by ext; simp [castGrid]
  change Q.A (castGrid v) = 0 at hv
  dsimp only
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add,Int.cast_mul,Int.cast_sub,compiled_num,compiled_num,compiled_num,compiled_num]
  simp only [e,e₀,Guard.val,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,Q.sym (castGrid z) (castGrid v),hv,map_zero,LinearMap.zero_apply]
  ring

theorem drift_step (h : ¬Q.Static) :
    let q := (compileGuard Q).num
    ∃ v : I → ℤ, ∃ M : ℤ, M ≠ 0 ∧ ∀ z k, q (z+k • v) = q z + k*M := by
  obtain ⟨v,hv,hb⟩ := integer_drift h
  let q := (compileGuard Q).num
  refine ⟨v,q v-q 0,?_,kernel_step hv⟩
  change Q.b (castGrid v) ≠ 0 at hb
  change Q.A (castGrid v) = 0 at hv
  have e₀ : castGrid (0 : I → ℤ) = 0 := by ext; simp [castGrid]
  apply sub_ne_zero.mpr
  intro e
  have t := congrArg (fun m : ℤ => (m:ℚ)) e
  change ((compileGuard Q).num v:ℚ) = ((compileGuard Q).num 0:ℚ) at t
  rw [compiled_num,compiled_num] at t
  have r := mul_left_cancel₀ (show ((compileGuard Q).den:ℚ) ≠ 0 by
    exact_mod_cast (compileGuard Q).pos.ne') t
  simp only [Guard.val,hv,e₀,LinearMap.zero_apply,map_zero,zero_add] at r
  exact hb (by linarith only [r])

theorem drift_empty (h : ¬Q.Static) (bd : Bool) :
    Q.region bd = ∅ ↔ bd = true ∧ (compileGuard Q).num.Excludes := by
  rw [← allowed_eq]
  let q := (compileGuard Q).num
  obtain ⟨v,M,hM,step⟩ := drift_step h
  change ∀ z k, q (z+k • v) = q z + k*M at step
  refine ⟨fun no => ?_,fun ⟨e,t⟩ => by subst bd; exact t.empty⟩
  cases bd with
  | false =>
    have p : 1 ≤ M*M := by
      have : 0 < M*M := mul_self_pos.mpr hM
      omega
    let k := -|q 0| * M
    have e : q (0+k • v) ≤ 0 := by
      rw [step]
      unfold k
      linarith only [le_abs_self (q 0),le_mul_of_one_le_right (abs_nonneg (q 0)) p]
    exact False.elim ((Set.eq_empty_iff_forall_notMem.mp no _) e)
  | true =>
    refine ⟨rfl,|M|,abs_pos.mpr hM,?_⟩
    intro w hw
    let z := fun i => (w i).val
    have hm : M ∣ |M| := by
      rcases le_total 0 M with a|a
      · rw [abs_of_nonneg a]
      rw [abs_of_nonpos a,dvd_neg]
    obtain ⟨k,hk⟩ := (hm.trans hw : M ∣ q z)
    have e : q (z+(-k) • v) = 0 := by rw [step,hk]; ring
    exact (Set.eq_empty_iff_forall_notMem.mp no _) e

end Squares.One.Search
