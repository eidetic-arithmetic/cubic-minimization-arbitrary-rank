import Squares.Grid
import Squares.Recovery
import Squares.Sublevels

/-! Finiteness via an injective list of bounded observations. -/
noncomputable section
namespace Squares.Digits.System
variable {d D : ℕ} {P : System d D} {n H : ℤ} {bd : Bool} {z y : P.Pt ℤ}

structure Bounds (n H : ℤ) (z : P.Pt ℤ) : Prop where
  mass : |z.M| ≤ H
  slack : |System.slack z| ≤ 2*H
  xcol : ∀ c, |errX z c| ≤ 2*H
  mcol : ∀ c, |errM z c| ≤ 2*H
  report : ∀ e, |residual n z.f e| ≤ 2*H
  charge : ∀ i, |cost z.M z.f i| ≤ 2*H
  pads : ∀ i, |pad z.f i| ≤ 2*H

theorem bounded (hz : On bd z) (hm : |z.M| ≤ H) (h : cubic n z ≤ H) : Bounds n H z := by
  obtain ⟨he,hc,hp⟩ := contributions n hz.2.1
  have hu := le_trans (le_abs_self _) hm
  have hE : energy n z ≤ 2*H := by
    linarith only [he,h,hu,energy_nn n hz.2.1]
  have hC : penalty z.M z.f ≤ 2*H := by linarith only [hc,h,hu]
  have hP : padCost (pad z.f) ≤ 2*H := by linarith only [hp,h,hu]
  have sq {v : ℤ} (a : v^2 ≤ energy n z) : |v| ≤ 2*H :=
    (abs_le_square _).trans (a.trans hE)
  refine ⟨hm, ?_, fun c => sq (controls n hz.2.1 c).colX,
    fun c => sq (controls n hz.2.1 c).colM, fun e => sq (residual_le n hz.2.1 e),
    fun i => (abs_le_square _).trans ((cost_le _ _ i).trans hC), ?_⟩
  · have hs := (controls n hz.2.1 (P.cell 0 0 .one)).slack
    change (z.t-z.X^2-z.M^2) * z.f P.unit ^ 2 ≤ _ at hs
    rw [hz.1, one_pow, mul_one] at hs
    rw [slack, abs_of_nonneg (by linarith only [hz.2.1] : 0 ≤ z.t - z.X^2 - z.M^2)]
    exact hs.trans hE
  · intro i
    exact (abs_le_square _).trans
      ((charge _ (fun j => sq_nonneg (pad z.f j)) i).trans hP)

def sublevel (P : System d D) (n : ℤ) (bd : Bool) (H : ℤ) :=
  {z : P.Pt ℤ | On bd z ∧ cubic n z ≤ H}

def observations (n : ℤ) (z : P.Pt ℤ) :=
  (z.M, slack z, base z.f, first z.f, errX z, errM z, residual n z.f, pad z.f)

theorem finite_bounded (S : Set (P.Pt ℤ)) (onS : ∀ z ∈ S, On bd z)
    (hS : ∀ z ∈ S, Bounds n H z) : S.Finite := by
  have mass : Few S (fun z => z.M) := Few.of_abs H (fun z hz => (hS z hz).mass)
  have sl : Few S slack := Few.of_abs (2*H) (fun z hz => (hS z hz).slack)
  have b : Few S (fun z => base z.f) := Few.of_abs (2*H) (fun z hz => (hS z hz).charge .xi)
  have init : Few S (fun z => first z.f) := by
    apply Few.pi
    intro s
    cases s with
    | one =>
      apply Few.of_abs 1
      intro z hz
      change |z.f P.unit| ≤ 1
      rw [(onS _ hz).1, abs_one]
    | mon w => exact Few.of_abs (2*H) (fun z hz => (hS z hz).charge (.mon w))
    | quo w => exact Few.of_abs (2*H) (fun z hz => (hS z hz).charge (.quo w))
  have xcol : Few S errX := Few.pi _
    (fun c => Few.of_abs (2*H) (fun z hz => (hS z hz).xcol c))
  have mcol : Few S errM := Few.pi _
    (fun c => Few.of_abs (2*H) (fun z hz => (hS z hz).mcol c))
  have rep : Few S (fun z => residual n z.f) := Few.pi _
    (fun e => Few.of_abs (2*H) (fun z hz => (hS z hz).report e))
  have pads : Few S (fun z => pad z.f) := Few.pi _
    (fun i => Few.of_abs (2*H) (fun z hz => (hS z hz).pads i))
  have all : Few S (observations n) :=
    mass.pair (sl.pair (b.pair (init.pair (xcol.pair (mcol.pair
      (rep.pair pads Prod.mk) Prod.mk) Prod.mk) Prod.mk) Prod.mk) Prod.mk) Prod.mk
  apply Set.Finite.of_finite_image all
  intro z hz y _ eq
  simp only [observations, Prod.mk.injEq] at eq
  obtain ⟨m, s, b', a, x, u, r, p⟩ := eq
  have same : Same n z y :=
    ⟨m, congrFun x, congrFun u, congrFun r, congrFun a, congrFun p⟩
  exact same.point (onS _ hz).1 b' s

theorem nonmember_finite (no : ¬P.Accepts n) (bd : Bool) (H : ℤ) :
    (P.sublevel n bd H).Finite :=
  finite_bounded _ (bd := bd) (n := n) (H := H) (fun _ h => h.1)
    (fun _ h => bounded h.1 ((cutoff no h.1).trans h.2) h.2)

theorem unique_zero (no : ¬P.Accepts n) (hz : On bd z) (hy : On bd y)
    (h : cubic n z = 0) (h' : cubic n y = 0) : z = y := by
  have a := bounded hz ((cutoff no hz).trans h.le) h.le
  have b := bounded hy ((cutoff no hy).trans h'.le) h'.le
  have zero {l r : ℤ} (hl : |l| ≤ 0) (hr : |r| ≤ 0) : l = r :=
    (abs_nonpos_iff.mp hl).trans (abs_nonpos_iff.mp hr).symm
  have same : Same n z y := by
    refine ⟨zero a.mass b.mass, fun c => zero (a.xcol c) (b.xcol c),
      fun c => zero (a.mcol c) (b.mcol c), fun e => zero (a.report e) (b.report e),
      ?_, fun i => zero (a.pads i) (b.pads i)⟩
    intro s
    cases s with
    | one => exact hz.1.trans hy.1.symm
    | mon w => exact zero (a.charge (.mon w)) (b.charge (.mon w))
    | quo w => exact zero (a.charge (.quo w)) (b.charge (.quo w))
  exact same.point hz.1 (zero (a.charge .xi) (b.charge .xi)) (zero a.slack b.slack)

end Squares.Digits.System
