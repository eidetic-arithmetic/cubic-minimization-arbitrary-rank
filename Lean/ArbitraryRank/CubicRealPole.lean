import CubicRealJumps

/-! The local contribution at a pole of q/p. Cancel common linear
factors before deciding whether a jump is counted. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Polynomial
open scoped Classical
variable {p q : ℝ[X]} {x : ℝ}

def Pole (x : ℝ) (p q : ℝ[X]) : Prop :=
  ∃ (n : ℕ) (u v : ℝ[X]), p = (X-C x)^(n+1) * u ∧ q = (X-C x)^n * v ∧ v.eval x ≠ 0

def charge (x : ℝ) (p q : ℝ[X]) : ℝ := if Pole x p q then jump (p*q) x else 0

theorem Pole.root (h : Pole x p q) : p.eval x = 0 := by
  obtain ⟨n,u,v,rfl,-⟩ := h
  simp

theorem pole_cancel (x : ℝ) (p q : ℝ[X]) :
    Pole x ((X-C x)*p) ((X-C x)*q) ↔ Pole x p q := by
  constructor
  · rintro ⟨_|n,u,v,hp,hq,hv⟩
    · have he := congrArg (eval x) hq
      simp at he
      exact (hv he.symm).elim
    · rw [pow_succ',mul_assoc] at hp hq
      exact ⟨n,u,v,mul_left_cancel₀ (X_sub_C_ne_zero x) hp,
        mul_left_cancel₀ (X_sub_C_ne_zero x) hq,hv⟩
  · rintro ⟨n,u,v,rfl,rfl,hv⟩
    exact ⟨n+1,u,v,by rw [pow_succ' _ (n+1),mul_assoc],by rw [pow_succ',mul_assoc],hv⟩

theorem jump_cancel (x : ℝ) (p q : ℝ[X]) :
    jump ((X-C x)*p * ((X-C x)*q)) x = jump (p*q) x := by
  simp only [jump,after_mul,before_mul,after_factor,before_factor]
  ring

theorem charge_cancel (x : ℝ) (p q : ℝ[X]) :
    charge x ((X-C x)*p) ((X-C x)*q) = charge x p q := by
  simp only [charge,pole_cancel,jump_cancel]

theorem cancel_pow (x : ℝ) (n : ℕ) (p q : ℝ[X]) :
    charge x ((X-C x)^n*p) ((X-C x)^n*q) = charge x p q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,mul_assoc,charge_cancel,ih]

theorem charge_nonroot (h : p.eval x ≠ 0) (q) : charge x p q = 0 :=
  ite_eq_right fun hp => h hp.root

theorem charge_at (h : p.eval x = 0) (k : q.eval x ≠ 0) :
    charge x p q = jump (p*q) x := by
  obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from h)
  exact ite_eq_left (show Pole x ((X-C x)*u) q from
    ⟨0,u,q,by simp,by simp,k⟩)

@[simp] theorem charge_zero_left (q : ℝ[X]) (x) : charge x 0 q = 0 := by simp [charge]
@[simp] theorem charge_zero_right (p : ℝ[X]) (x) : charge x p 0 = 0 := by simp [charge]

theorem charge_both (x : ℝ) (p q : ℝ[X]) :
    charge x p q + charge x q p = jump (p*q) x := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases he : p.eval x = 0
  · by_cases hq : q.eval x = 0
    · obtain ⟨a,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from he)
      obtain ⟨b,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot q x from hq)
      rw [charge_cancel,charge_cancel,jump_cancel]
      exact charge_both x a b
    · rw [charge_at he hq,charge_nonroot hq,add_zero]
  · rw [charge_nonroot he,zero_add]
    by_cases hq : q.eval x = 0
    · rw [charge_at hq he,mul_comm]
    · rw [charge_nonroot hq,jump_nonroot (by rw [eval_mul];exact mul_ne_zero he hq)]
termination_by p.natDegree
decreasing_by
  subst p
  rw [natDegree_mul (X_sub_C_ne_zero x) (right_ne_zero_of_mul hp),natDegree_X_sub_C]
  omega

theorem charge_add (x : ℝ) (p q a : ℝ[X]) :
    charge x p (q + p*a) = charge x p q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases he : p.eval x = 0
  · by_cases hq : q.eval x = 0
    · obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from he)
      obtain ⟨v,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot q x from hq)
      rw [mul_assoc (X-C x) u,← mul_add,charge_cancel,charge_cancel]
      exact charge_add x u v a
    · have hh : (q+p*a).eval x = q.eval x := by rw [eval_add,eval_mul,he,zero_mul,add_zero]
      have hn : (q+p*a).eval x ≠ 0 := hh ▸ hq
      rw [charge_at he hn,charge_at he hq,jump,jump,after_mul,after_mul,
        before_mul,before_mul,after_eq hq,before_eq hq,after_eq hn,
        before_eq hn,hh]
  · rw [charge_nonroot he,charge_nonroot he]
termination_by p.natDegree
decreasing_by
  subst p
  rw [natDegree_mul (X_sub_C_ne_zero x) (right_ne_zero_of_mul hp),natDegree_X_sub_C]
  omega

theorem charge_mod (x : ℝ) (p q : ℝ[X]) : charge x p (q%p) = charge x p q := by
  simpa only [EuclideanDomain.mod_add_div] using (charge_add x p (q%p) (q/p)).symm

#print axioms charge_mod
end CubicMin.RealQE
