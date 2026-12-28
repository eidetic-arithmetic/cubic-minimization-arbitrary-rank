import Squares.DriftModulus

/-! A rational solution of A p = b and an integral kernel direction
with nonzero linear price are complementary certificates. -/

namespace Squares.One.Search
open Guard Set
variable {I : Type} [Fintype I] [DecidableEq I]

theorem prices_equal {L R : Price (I → ℚ)} (e : ∀ i, L (unitQ i) = R (unitQ i)) :
    L = R := by
  apply LinearMap.ext
  intro v
  rw [linear_read L,linear_read R]
  simp only [e]

def asQ (v : I → ℤ) : I → ℚ := fun i => v i

variable (Q : Guard I)

def neutral : Seek Q.Static :=
  ((Supply.coded ℤ).some fun d => (Seek.check (0 < d)).both
    (((Supply.coded ℤ).vec I).some fun z =>
      Seek.check (∀ i, Q.A (asQ z) (unitQ i) = (d:ℚ) * Q.b (unitQ i)))).iff (by
        constructor
        · rintro ⟨d,hd,z,h⟩ v hv
          have e : Q.A (asQ z) = (d:ℚ) • Q.b := prices_equal h
          have he := Q.sym (asQ z) v
          rw [e,hv,LinearMap.zero_apply,LinearMap.smul_apply,smul_eq_mul] at he
          exact (mul_eq_zero.mp he).resolve_left (by positivity)
        intro h
        obtain ⟨p,hp⟩ := Q.sym.solve h
        obtain ⟨d,hd,z,hz⟩ := common_denominator p
        refine ⟨d,by omega,z,fun i => ?_⟩
        change asQ z = (d:ℚ) • p at hz
        rw [hz,map_smul,hp,LinearMap.smul_apply,smul_eq_mul,Int.cast_natCast])

def drifting : Seek (¬Q.Static) :=
  (((Supply.coded ℤ).vec I).some fun z => Seek.check
    ((∀ i, Q.A (asQ z) (unitQ i) = 0) ∧ Q.b (asQ z) ≠ 0)).iff (by
      constructor
      · rintro ⟨z,hz,p⟩ h
        exact p (h (asQ z) (prices_equal hz))
      intro h
      obtain ⟨z,hz,p⟩ := integer_drift h
      change Q.A (asQ z) = 0 at hz
      exact ⟨z,fun i => by rw [hz]; rfl,p⟩)

def stationary : Decidable Q.Static := (neutral Q).decideBy (drifting Q)

def pointFound (bd : Bool) : Seek (Q.region bd).Nonempty :=
  (((Supply.coded ℤ).vec I).some fun z =>
    Seek.check (accepted bd ((compileGuard Q).num z))).iff (by rw [← allowed_eq]; rfl)

def driftInhabited (h : ¬Q.Static) (bd : Bool) : Decidable (Q.region bd).Nonempty :=
  (pointFound Q bd).decideBy (((Seek.check (bd = true)).both (compileGuard Q).num.excludes).iff
    (by rw [Set.not_nonempty_iff_eq_empty,drift_empty h]))

end Squares.One.Search
