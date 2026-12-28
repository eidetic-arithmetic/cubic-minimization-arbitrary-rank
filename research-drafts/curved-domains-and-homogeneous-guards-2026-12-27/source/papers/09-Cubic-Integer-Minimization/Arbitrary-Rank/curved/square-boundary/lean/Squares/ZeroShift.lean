import Squares.High

/-!
In the zero-cube case every fixed kernel vector gives an affine function
of the abscissa that is nonnegative on the whole integer line. Hence the
quadratic height coefficient is constant and the tilt on the kernel is fixed.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set

variable {I : Type} [Fintype I] [DecidableEq I] {P : Pencil (I → ℚ)}
  {s : ℤ[X]} {z : I → ℚ} {p : ℤ → I → ℚ}

theorem Safe.second (h : P.Safe s) (ha : P.a = 0) {v : I → ℚ} (hv : P.A v = 0)
    (x : ℤ) : 0 ≤ P.b x + 2*P.l x v + P.base x v v := by
  obtain ⟨m,hm⟩ := (h.columns x).vertical
  apply second_sign (b := P.q x + 2*P.r x v + tr P.A/4)
    (c := P.c x - m + (tr P.B + (x : ℚ)*tr P.D)/4)
  filter_upwards [eventually_ge_atTop (eval x s)] with t ht
  have e := hm t ht ((t : ℚ) • v)
  simp only [raw_eq,margin,map_smul,LinearMap.smul_apply,smul_eq_mul,ha,hv,
    LinearMap.zero_apply] at e
  linarith only [e]

theorem Safe.tilt (h : P.Safe s) (ha : P.a = 0) :
    P.b₁ = 0 ∧ ∀ v, P.A v = 0 → P.l₁ v = 0 := by
  have eq (v : I → ℚ) (hv : P.A v = 0) : P.b₁ + 2*P.l₁ v = 0 := by
    apply affine_nonneg (c := P.b₀ + 2*P.l₀ v + P.B v v)
    intro x
    have z := h.second ha hv x
    simp only [b,l,base,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      h.varying hv] at z
    linarith only [z]
  have eb : P.b₁ = 0 := by simpa using eq 0 (map_zero _)
  exact ⟨eb,fun v hv => by linarith only [eb,eq v hv]⟩

def lead {V : Type} [AddCommGroup V] [Module ℚ V] (P : Pencil V) (z : V) :=
  P.b₀ - P.B z z

structure Shift (P : Pencil (I → ℚ)) (z : I → ℚ) (p : ℤ → I → ℚ) : Prop where
  zero : P.a = 0
  constant : P.b₁ = 0
  tilt : P.A z = 0
  stable : P.D z z = 0
  deg : PolySeq 1 p
  equation : ∀ x, P.A (p x) + P.base x z = P.l x
  positive : 0 ≤ P.lead z

theorem Safe.shift (h : P.Safe s) (ha : P.a = 0) : ∃ z p, P.Shift z p := by
  obtain ⟨hb,hl⟩ := h.tilt ha
  obtain ⟨z,u,hz,he⟩ := P.sa.solve_pair P.sb (l := P.l₀) (by
    intro v hv hB
    simpa [l] using (h.common hv hB 0).2.1)
  obtain ⟨v,hv⟩ := P.sa.solve (l := P.l₁ - P.D z) (by
    intro w hw
    rw [LinearMap.sub_apply,hl w hw,h.mixed hz hw,sub_zero])
  refine ⟨z,_,ha,hb,hz,h.varying hz,PolySeq.affine u v,?_,?_⟩
  · intro x
    apply LinearMap.ext
    intro w
    simp only [base,l,← he,map_add,map_smul,hv,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,smul_eq_mul]
    ring
  have test := h.second ha (v := -z) (by rw [map_neg,hz,neg_zero]) 0
  simp only [base,b,l,← he,Int.cast_zero,zero_smul,zero_mul,add_zero,map_neg,LinearMap.neg_apply,
    LinearMap.add_apply,P.sa u z,hz,LinearMap.zero_apply] at test
  unfold lead
  linarith only [test]

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def slope (P : Pencil V) (x : ℤ) (z p w : V) :=
  P.A w w + P.q x - 2*P.r x z - P.A p p

omit [Fintype I] [DecidableEq I] in
theorem Shift.identity (h : P.Shift z p) (x : ℤ) (t : ℚ) (w : I → ℚ) :
    P.val x t (w - p x - t • z) = P.lead z * t^2 + P.slope x z (p x) w * t +
      P.val x 0 (w - p x) := by
  have hz : P.base x z z = P.B z z := by simp [base,h.stable]
  simp only [val_eq,lead,slope,b,← h.equation x,map_sub,map_smul,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    h.zero,h.constant,P.sa w z,P.sa (p x) z,P.sa w (p x),P.base_sym x w z,
    P.base_sym x (p x) z,h.tilt,hz,LinearMap.zero_apply]
  ring

end Squares.One.Pencil
