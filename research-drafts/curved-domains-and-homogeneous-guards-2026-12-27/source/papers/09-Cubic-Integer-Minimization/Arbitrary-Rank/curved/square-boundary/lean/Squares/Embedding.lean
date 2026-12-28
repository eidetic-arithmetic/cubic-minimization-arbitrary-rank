import Squares.IntegralReadings

/-! Existence of the integral projection, including equality constraints and
epigraphs without any integer zero of the original quadratic. -/
noncomputable section
namespace Squares.One.Guard
open Set

variable {I : Type} {Q : Guard I} {o : I → ℤ}
    {E : Axes Q o} {bd : Bool}

namespace Axes.Scaled
variable (S : E.Scaled)

theorem recover {z y} (hx : S.X z = S.X y) (hm : S.M z = S.M y)
    (ht : S.T z = S.T y) (hr : S.R z = S.R y) : z = y := by
  have hd : (S.d : ℚ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr S.pd)
  have hc : (S.c : ℚ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr S.pc)
  have eq : castGrid (z-o) = castGrid (y-o) := by
    apply E.recover
    · apply mul_left_cancel₀ hd
      rw [← S.σx,← S.σx,hx]
    · apply mul_left_cancel₀ hd
      rw [← S.σm,← S.σm,hm]
    · apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 hd))
      rw [← S.σt,← S.σt,ht]
    funext i
    apply mul_left_cancel₀ hd
    rw [← S.σr,← S.σr,hr]
  have h : z-o = y-o := funext fun i => Int.cast_injective (α := ℚ) (congrFun eq i)
  exact sub_left_inj.mp h

theorem project (z) (hz : Q.val (castGrid z) ≤ Q.val (castGrid o)) :
    S.a*(S.X z)^2 + S.b*(S.M z)^2 ≤ S.T z := by
  have eq : castGrid o + castGrid (z-o) = castGrid z := by funext; simp [castGrid]
  rw [← eq,difference] at hz
  have le : E.a*(E.X (castGrid (z-o)))^2+E.b*(E.M (castGrid (z-o)))^2 ≤
      Q.height o (castGrid (z-o)) := (E.bound _).trans (by linarith only [hz])
  apply Int.cast_le (R := ℚ) |>.mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,S.σx,S.σm,S.σt,S.wa,S.wb]
  have hc : (0 : ℚ) < S.c := Int.cast_pos.mpr S.pc
  have b := mul_le_mul_of_nonneg_left le (show (0 : ℚ) ≤ S.c*S.d^2 by positivity)
  linarith only [b]

theorem realize (L : LiftBase I) (r : ℤ)
    (hp : ∀ x m : ℤ, castGrid (L.atPair x m - o) =
      E.chart (r*x) (r*m) (E.a*(r*x)^2+E.b*(r*m)^2))
    (x m : ℤ) :
    let z := L.atPair x m
    Q.val (castGrid z) = Q.val (castGrid o) ∧ S.X z = S.d*r*x ∧ S.M z = S.d*r*m ∧
      S.T z = S.a*(S.d*r*x)^2 + S.b*(S.d*r*m)^2 ∧ S.R z = 0 := by
  let z := L.atPair x m
  have eq : castGrid o + castGrid (L.atPair x m-o) = castGrid z := by
    funext; simp [z,castGrid]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Q.val (castGrid z) = _
    rw [← eq,hp,E.feasible]
  · apply Int.cast_injective (α := ℚ)
    rw [S.σx,hp,E.chart_X]
    push_cast
    ring
  · apply Int.cast_injective (α := ℚ)
    rw [S.σm,hp,E.chart_M]
    push_cast
    ring
  · apply Int.cast_injective (α := ℚ)
    rw [S.σt,hp,E.chart_H]
    push_cast
    rw [S.wa,S.wb]
    ring
  funext i
  apply Int.cast_injective (α := ℚ)
  rw [S.σr,hp,E.chart_rest]
  simp

include S in
theorem assemble (hi : ∀ z ∈ Q.region bd, Q.val (castGrid z) ≤ Q.val (castGrid o))
    (lo : ∀ z : I → ℤ, Q.val (castGrid z) = Q.val (castGrid o) → z ∈ Q.region bd)
    [Fintype I] : ∃ P : Readings (Q.region bd), ∀ x m,
      Q.val (castGrid (P.L.atPair x m)) = Q.val (castGrid o) := by
  obtain ⟨r,hr,L,_,hp⟩ := E.lattice_lift
  refine ⟨⟨S.X,S.M,S.T,S.R,affine_of S.σx,affine_of S.σm,affine_of S.σt,
    fun i => affine_of (l := (LinearMap.proj i).comp E.rest) (k := (S.d : ℚ))
      (o := o) (fun z => S.σr z i),S.a,S.b,S.d*r,S.pa,S.pb,mul_pos S.pd hr,
    fun _ _ => S.recover,fun z hz => S.project z (hi z hz),L,fun x m => ?_⟩,fun x m => (S.realize L r hp x m).1⟩
  have h := S.realize L r hp x m
  exact ⟨lo _ h.1,h.2⟩

end Axes.Scaled

def top (Q : Guard I) (bd : Bool) := {z ∈ Q.region bd | ∀ w ∈ Q.region bd,
  Q.val (castGrid w) ≤ Q.val (castGrid z)}

theorem readings_top [Fintype I] (h : ¬ Q.Easy bd) :
    ∃ S : Readings (Q.region bd), ∀ x m, S.L.atPair x m ∈ Q.top bd := by
  obtain ⟨o,_,hi,lo⟩ := Q.top_level (bd := bd) (nonempty_iff_ne_empty.mpr
    (fun he => h (Or.inl he)))
  obtain ⟨E⟩ := two_axes (Q := Q) (fun hr => h (.inr (.inr hr)))
    (fun hb => h (.inr (.inl hb))) o
  obtain ⟨S⟩ := E.scale
  obtain ⟨P,hP⟩ := S.assemble hi lo
  exact ⟨P,fun x m => ⟨(P.lift x m).1,fun w hw => (hi w hw).trans_eq (hP x m).symm⟩⟩

theorem readings [Fintype I] (h : ¬ Q.Easy bd) : Nonempty (Readings (Q.region bd)) :=
  ⟨(readings_top h).choose⟩

end Squares.One.Guard
