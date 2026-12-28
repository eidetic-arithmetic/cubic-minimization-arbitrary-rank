import Squares.Projection

/-! Clearing the denominators in the distinguished quadratic section. -/
noncomputable section
namespace Squares.One
variable {I : Type}

/-- A quadratic lattice map with no mixed term. -/
structure LiftBase (I : Type) where
  o : I → ℤ
  u : I → ℤ
  v : I → ℤ
  p : I → ℤ
  q : I → ℤ

def LiftBase.atPair (L : LiftBase I) (x m : ℤ) : I → ℤ :=
  L.o + x • L.u + m • L.v + x^2 • L.p + m^2 • L.q

namespace Guard.Axes
variable {Q : Guard I} {o : I → ℤ} (E : Axes Q o)

theorem lattice_lift [Fintype I] :
    ∃ r : ℤ, 0 < r ∧ ∃ L : LiftBase I, L.o = o ∧
      ∀ x m : ℤ, castGrid (L.atPair x m - o) =
        E.chart (r*x) (r*m) (E.a*(r*x)^2+E.b*(r*m)^2) := by
  let V : Fin 4 → I → ℚ := fun j =>
    if j = 0 then E.u else if j = 1 then E.v else if j = 2 then E.a • E.k else E.b • E.k
  obtain ⟨d,hd,w,hw⟩ := common_denominator (fun ji : Fin 4 × I => V ji.1 ji.2)
  let L : LiftBase I := ⟨o,fun i => w (0,i),fun i => w (1,i),
    fun i => d * w (2,i),fun i => d * w (3,i)⟩
  refine ⟨d,by positivity,L,rfl,fun x m => ?_⟩
  funext i
  have w₀ : (w (0,i) : ℚ) = d*E.u i := by simpa [V,times] using congrFun hw (0,i)
  have w₁ : (w (1,i) : ℚ) = d*E.v i := by simpa [V,times] using congrFun hw (1,i)
  have w₂ : (w (2,i) : ℚ) = d*(E.a*E.k i) := by simpa [V,times] using congrFun hw (2,i)
  have w₃ : (w (3,i) : ℚ) = d*(E.b*E.k i) := by simpa [V,times] using congrFun hw (3,i)
  simp only [castGrid,LiftBase.atPair,L,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    w₀,w₁,w₂,w₃,chart]
  ring

theorem weights :
    ∃ c a b : ℤ, 0 < c ∧ 0 < a ∧ 0 < b ∧ (a : ℚ) = c*E.a ∧ (b : ℚ) = c*E.b := by
  obtain ⟨d,hd,u,he⟩ := common_denominator (fun i : Bool => if i then E.a else E.b)
  have ha : (u true : ℚ) = (d : ℚ)*E.a := congrFun he true
  have hb : (u false : ℚ) = (d : ℚ)*E.b := congrFun he false
  exact ⟨d,u true,u false,by positivity,
    Int.cast_pos.mp (ha.symm ▸ mul_pos (by positivity : 0 < (d : ℚ)) E.up),
    Int.cast_pos.mp (hb.symm ▸ mul_pos (by positivity : 0 < (d : ℚ)) E.vp),
    by simpa using ha,by simpa using hb⟩

end Guard.Axes
end Squares.One
