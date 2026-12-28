import Squares.Plane

/-!
The structural half of the rank classification in the original lattice
coordinates. The rank is taken over ℚ. The linear price can be arbitrary.
-/
noncomputable section
namespace Squares.One
open Set Squares.One.Lattice

theorem clear_four (a b c d : ℚ) :
    ∃ r : ℚ, 0 < r ∧ ∃ A B C D : ℤ, r*a = A ∧ r*b = B ∧ r*c = C ∧ r*d = D := by
  let v : Fin 4 → ℚ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  obtain ⟨r,hr,z,hz⟩ := common_denominator v
  refine ⟨r,by positivity,z 0,z 1,z 2,z 3,?_,?_,?_,?_⟩
  · simpa [v,times] using congrFun hz.symm 0
  · simpa [v,times] using congrFun hz.symm 1
  · simpa [v,times] using congrFun hz.symm 2
  simpa [v,times] using congrFun hz.symm 3

namespace Cubic
variable {I : Type} [Fintype I]

def parabola (I : Type) (a b c d : ℚ) (bd : Bool) : Set (Var I → ℤ) :=
  {z | if bd then a*(z .x : ℚ)^2 + b*z .x + c = d*z .t
    else a*(z .x : ℚ)^2 + b*z .x + c ≤ d*z .t}

theorem parabola_case {a d : ℚ} (ha : 0 < a) (hd : 0 < d) (b c : ℚ) (bd : Bool)
    (p : MvPolynomial (Var I) ℤ) (hp : p.totalDegree ≤ 3) :
    Resolved (parabola I a b c d bd) (fun v => MvPolynomial.eval v p) := by
  obtain ⟨r,hr,A,B,C,D,e₁,e₂,e₃,e₄⟩ := clear_four a b c d
  have hA : 0 < A := Int.cast_pos.mp (e₁ ▸ mul_pos hr ha)
  have hD : 0 < D := Int.cast_pos.mp (e₄ ▸ mul_pos hr hd)
  have eq : parabola I a b c d bd =
      {z | if bd then A*z Var.x^2 + B*z Var.x + C = D*z Var.t
        else A*z Var.x^2 + B*z Var.x + C ≤ D*z Var.t} := by
    ext z
    cases bd
    · change a*(z .x : ℚ)^2 + b*z .x + c ≤ d*z .t ↔ _
      rw [← mul_le_mul_iff_right₀ hr,mul_add,mul_add,← mul_assoc r a,← mul_assoc r b,
        ← mul_assoc r d,e₁,e₂,e₃,e₄]
      change _ ↔ A*z Var.x^2 + B*z Var.x + C ≤ D*z Var.t
      norm_cast
    change a*(z .x : ℚ)^2 + b*z .x + c = d*z .t ↔ _
    rw [← mul_right_inj' hr.ne',mul_add,mul_add,← mul_assoc r a,← mul_assoc r b,
      ← mul_assoc r d,e₁,e₂,e₃,e₄]
    change _ ↔ A*z Var.x^2 + B*z Var.x + C = D*z Var.t
    norm_cast
  rw [eq]
  exact rational_square p hp A B C D hA hD bd

end Cubic

namespace Guard
variable {I : Type} [Fintype I] {Q : Guard I} {f : MvPolynomial I ℤ}

omit [Fintype I] in
theorem plane_case (hf : f.totalDegree ≤ 3) (bd : Bool) {X : Charge I}
    (hx : ∀ z, X z = 0 ↔ Q.image z = 0) {n : ℕ} (P : Plane X (restrict Q.b) n) :
    Resolved (Q.region bd) (fun z => MvPolynomial.eval z f) := by
  let α := Q.A (castGrid P.p) (castGrid P.p)
  let β := restrict Q.b P.p
  let d := -restrict Q.b P.u
  have hα : 0 < α := by
    apply lt_of_le_of_ne (Q.psd _)
    intro he
    exact P.xp.ne ((hx _).mpr (Q.sym.null Q.psd he.symm))
  have hd : 0 < d := neg_pos.mpr P.yu
  let D := Cubic.parabola (Fin n) α β Q.c d bd
  have iff (v : Cubic.Var (Fin n) → ℤ) : P.useFrame v ∈ Q.region bd ↔ v ∈ D := by
    have e := square_value hx (P.prices v).1
    rw [(P.prices v).2] at e
    simp only [region,D,Cubic.parabola,mem_ofPred_eq,e,α,β,d]
    split <;> constructor <;> intro h <;> linarith only [h]
  have eq : Q.region bd = P.useFrame '' D := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,rfl⟩ := P.bijective.2 z
      exact ⟨w,(iff w).mp hz,rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact (iff w).mpr hw
  rw [eq]
  exact push hf (Cubic.frame_affine 0 P.p P.u P.B)
    (fun _ _ _ _ h => P.bijective.1 h) (Cubic.parabola_case hα hd β Q.c bd)

/-- Rank one with drift, rank zero, all static constraints, and empty domains. -/
theorem resolved (Q : Guard I) (f : MvPolynomial I ℤ) (hf : f.totalDegree ≤ 3) (bd : Bool)
    (easy : (Q.region bd = ∅) ∨ (∀ v, Q.A v = 0 → Q.b v = 0) ∨
      Module.finrank ℚ Q.A.range ≤ 1) :
    Resolved (Q.region bd) (fun z => MvPolynomial.eval z f) := by
  by_cases h : Q.Static
  · exact static_case h hf bd
  rcases easy with he|hs|hr
  · rw [he]
    exact Resolved.empty _
  · exact False.elim (h hs)
  obtain ⟨X,hx⟩ := one_price hr
  by_cases nz : ∃ z, X z ≠ 0
  · obtain ⟨z,hz,hb⟩ := integer_drift h
    obtain ⟨_,⟨P⟩⟩ := Plane.exists_of (Y := restrict Q.b) nz ⟨z,(hx z).mpr hz,hb⟩
    exact plane_case hf bd hx P
  exact zero_image (fun z => (hx z).mp (not_not.mp fun bad => nz ⟨z,bad⟩)) hf bd

end Guard
end Squares.One
