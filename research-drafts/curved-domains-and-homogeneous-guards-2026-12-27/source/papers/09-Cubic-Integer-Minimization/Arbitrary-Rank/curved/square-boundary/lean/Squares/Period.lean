import Squares.ShiftRising
import Squares.Vertical

/-!
One common period of the *combined* rational shift. Its vertical move
acts on the original integer coordinates, with a polynomial cost law.
-/
noncomputable section
namespace Squares.One.Pencil
open Polynomial Filter Set
variable {I : Type} [Fintype I] {P : Pencil (I → ℚ)}
  {F : Sheet I} {e z : I → ℚ} {p : ℤ → I → ℚ} {s : ℤ[X]}

theorem clear_period (e z : I → ℚ) :
    ∃ D : ℤ, 1 ≤ D ∧ ∃ j : I → ℤ, castGrid j = (D : ℚ) • (-(e+z)) := by
  obtain ⟨d,hd,j,hj⟩ := common_denominator (-(e+z))
  refine ⟨d,by omega,j,?_⟩
  rw [Int.cast_natCast]
  exact hj

variable {D : ℤ} {j : I → ℤ}

omit [Fintype I] in
theorem period_grid (hj : castGrid j = (D : ℚ) • (-(e+z))) (t k : ℤ)
    (v : I → ℤ) (u : I → ℚ) :
    ((t+D*k : ℤ) : ℚ) • e + castGrid (v + k • j) =
    (t : ℚ) • e + castGrid v + u + (t : ℚ) • z - u - ((t+D*k : ℤ) : ℚ) • z := by
  funext i
  have hi := congrFun hj i
  simp only [castGrid,Pi.smul_apply,Pi.neg_apply,Pi.add_apply,smul_eq_mul] at hi
  simp only [castGrid,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  simp only [Int.cast_add,Int.cast_mul,hi]
  ring

def priceStep (P : Pencil (I → ℚ)) (e z : I → ℚ) (p : ℤ → I → ℚ)
    (x t : ℤ) (v : I → ℤ) :=
  2*P.lead z*(t : ℚ) + P.slope x z (p x) ((t : ℚ) • e + castGrid v + p x + (t : ℚ) • z)

theorem Grid.law (g : P.Grid F 0 e) (h : P.Shift z p)
    (hj : castGrid j = (D : ℚ) • (-(e+z))) (x t k : ℤ) (v : I → ℤ) :
    (F.val (x,t+D*k) (v+k • j) : ℚ) =
    (F.val (x,t) v : ℚ) + P.priceStep e z p x t v * D * k + P.lead z*((D : ℚ)*k)^2 := by
  let w := (t : ℚ) • e + castGrid v + p x + (t : ℚ) • z
  have ew : (t : ℚ) • e + castGrid v = w - p x - (t : ℚ) • z := by
    unfold w
    abel
  rw [← g,← g,← val,← val,period_grid hj t k v (p x)]
  change P.val x _ (w - p x - _) = P.val x _ _ + _ + _
  rw [ew,h.identity,h.identity,Int.cast_add,Int.cast_mul]
  unfold priceStep w
  ring

theorem Grid.slope_nonnegative (g : P.Grid F 0 e) (h : P.Shift z p)
    (hD : 1 ≤ D) (hj : castGrid j = (D : ℚ) • (-(e+z))) (hz : P.lead z = 0)
    (he : ¬ F.Escapes (Sheet.epi s)) (x t : ℤ) (ht : eval x s ≤ t) (v : I → ℤ) :
    0 ≤ P.priceStep e z p x t v := by
  obtain ⟨m,hm⟩ := (F.regular_column s x).lower (fun b => he (b.mono (fun _ a => a.1)))
  have hp : 0 < (D : ℚ) := by exact_mod_cast (show (0 : ℤ) < D by omega)
  apply nonneg_of_mul_nonneg_left _ hp
  apply top_sign (PolySeq.const (n := 0) ((F.val (x,t) v : ℚ) - m)) (k := 1) (by decide)
  filter_upwards [eventually_ge_atTop 0] with k hk
  have ht' : eval x s ≤ t+D*k :=
    ht.trans (le_add_of_nonneg_right (mul_nonneg (by omega) hk))
  have lo : (m : ℚ) ≤ (F.val (x,t+D*k) (v+k • j) : ℚ) :=
    Int.cast_le.mpr (hm _ ⟨ht',rfl⟩ _)
  rw [g.law h hj,hz] at lo
  linarith only [lo]

variable [DecidableEq I]

theorem Grid.nondecreasing (g : P.Grid F 0 e) (h : P.Shift z p)
    (hD : 1 ≤ D) (hj : castGrid j = (D : ℚ) • (-(e+z)))
    (safe : P.Safe s) (hs : Tall s) (he : ¬ F.Escapes (Sheet.epi s)) :
    ∀ᶠ x in cofinite, ∀ t : ℤ, eval x s ≤ t → ∀ v k, (0 : ℤ) ≤ k →
      F.val (x,t) v ≤ F.val (x,t+D*k) (v+k • j) := by
  have increasing : ∀ᶠ x in cofinite, ∀ t : ℤ, eval x s ≤ t → ∀ v,
      0 ≤ P.priceStep e z p x t v := by
    rcases h.positive.eq_or_lt with hz|hp
    · exact Eventually.of_forall (g.slope_nonnegative h hD hj hz.symm he)
    filter_upwards [h.rising safe hs hp] with x hx
    exact fun t ht v => (hx t ht _).le
  filter_upwards [increasing] with x hx
  intro t ht v k hk
  have hp : (0 : ℚ) ≤ D := by exact_mod_cast (show (0 : ℤ) ≤ D by omega)
  have hk' : (0 : ℚ) ≤ k := by exact_mod_cast hk
  rw [← Int.cast_le (R := ℚ),g.law h hj]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hx t ht v) hp) hk'))
    (mul_nonneg h.positive (sq_nonneg _))

end Squares.One.Pencil
