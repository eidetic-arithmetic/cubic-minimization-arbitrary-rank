import Squares.Recovery
import Squares.Convexity

/-! Both separate strict convexity statements and the height derivative for the first formula. -/
noncomputable section
namespace Squares.Digits
variable {d D : ℕ} {R : Type} [CommRing R]

theorem Read.combine {S : Type} (p : Read S) (a b : R)
    (f g : ℕ → ℕ → S → R) (i j : ℕ) :
    p.read (fun x y t => mix a b (f x y t) (g x y t)) i j =
      mix a b (p.read f i j) (p.read g i j) := by
  induction p generalizing i j with
  | zero => simp [read, mix]
  | start _ => rfl
  | add p q u v => rw [read, read, read, u, v]; unfold mix; ring
  | sub p q u v => rw [read, read, read, u, v]; unfold mix; ring
  | scale c p u => rw [read, read, read, u]; unfold mix; ring
  | shift i j _ u => exact u _ _

namespace System
variable {P : System d D} (n a b : R)

def blend (a b : R) (f g : P.Free R) : P.Free R := fun i => mix a b (f i) (g i)

def combine (a b : R) (z y : P.Pt R) : P.Pt R := {z with f := blend a b z.f y.f}

def direction (n : R) (z : P.Pt R) :=
  128^2 * energy n z + penalty 0 z.f + padCost (pad z.f)

def weight (f : P.Free R) := ∑ c : P.Col, f (.inl (c,0))^2

def boundary (f : P.Free R) (x m : R) : P.Pt R := ⟨x,m,x^2+m^2,f⟩

theorem mix_residual (f g : P.Free R) (e : P.Err) :
    residual n (blend a b f g) e = mix a b (residual n f e) (residual n g e) := by
  cases e with
  | eqn h l => exact (P.expr l).combine a b (table f) (table g) _ _
  | _ => simp only [residual, blend, table, mix]; ring

theorem mix_cost (m k : R) (f g : P.Free R) (i : Cost d D) :
    cost (mix a b m k) (blend a b f g) i = mix a b (cost m f i) (cost k g i) := by
  cases i <;> simp only [cost, first, base, table, blend, mix] <;> ring

theorem cost_gap (m k : R) (f g : P.Free R) :
    penalty (interp a m k) (blend a (1-a) f g) =
      gap a (penalty m f) (penalty k g) (penalty (mix 1 (-1) m k) (blend 1 (-1) f g)) := by
  unfold penalty
  simp only [interp, mix_cost, square_gap, sum_gap]

theorem height_change (z : P.Pt R) (t : R) :
    cubic n {z with t := t} - cubic n z = 128^2 * (t-z.t) * weight z.f := by
  have col (c) : guard {z with t := t} c =
      guard z c + (t-z.t)*z.f (.inl (c,0))^2 := by
    simp only [guard]
    ring
  simp only [cubic, energy, col, Finset.sum_add_distrib, ← Finset.mul_sum, weight]
  ring

theorem free_gap (z y : P.Pt R) (hx : y.X = z.X) (hm : y.M = z.M) (ht : y.t = z.t) :
    cubic n (combine a (1-a) z y) =
      gap a (cubic n z) (cubic n y) (direction n (combine 1 (-1) z y)) := by
  have col (c) : guard (combine a (1-a) z y) c =
      gap a (guard z c) (guard y c) (guard (combine 1 (-1) z y) c) := by
    simp only [guard, combine, blend, hx, hm, ht, gap, interp, mix]
    ring
  have g : ∑ c, guard (combine a (1-a) z y) c =
      gap a (∑ c, guard z c) (∑ c, guard y c) (∑ c, guard (combine 1 (-1) z y) c) := by
    simp only [col, sum_gap]
  have pen := cost_gap a z.M z.M z.f y.f
  rw [show interp a z.M z.M = z.M by unfold interp mix; ring,
    show mix 1 (-1) z.M z.M = 0 by unfold mix; ring] at pen
  simp only [cubic, energy, direction, g]
  simp only [combine, hm, pen, mix_residual, square_gap, padCost, pad, blend, sum_gap]
  unfold gap interp mix
  ring

theorem reverse_gap (f : P.Free R) (x m y k : R) :
    cubic n (boundary f (interp a x y) (interp a m k)) =
      gap a (cubic n (boundary f x m)) (cubic n (boundary f y k))
        (128^2*((x-y)^2+(m-k)^2)*weight f + penalty (m-k) (0 : P.Free R)) := by
  have col (c) : guard (boundary f (interp a x y) (interp a m k)) c =
      gap a (guard (boundary f x m) c) (guard (boundary f y k) c)
        (((x-y)^2+(m-k)^2)*f (.inl (c,0))^2) := by
    simp only [guard, boundary, gap, interp, mix]
    ring
  have pen := cost_gap a m k f f
  rw [show blend a (1-a) f f = f by funext; unfold blend mix; ring,
    show blend 1 (-1) f f = 0 by funext; simp [blend,mix],
    show mix 1 (-1) m k = m-k by unfold mix; ring] at pen
  simp only [cubic, energy, col, sum_gap, ← Finset.mul_sum, weight]
  simp only [boundary, pen]
  unfold gap interp mix
  ring

section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R]

theorem unit_weight (f : P.Free R) (h : f P.unit = 1) : 1 ≤ weight f := by
  have hw := charge (fun c => f (.inl (c,0))^2) (fun _ => sq_nonneg _) (P.cell 0 0 .one)
  change f P.unit ^ 2 ≤ weight f at hw
  rwa [h, one_pow] at hw

theorem height_strict (z : P.Pt R) (h : z.f P.unit = 1) (t : R) (ht : z.t < t) :
    cubic n z < cubic n {z with t := t} := by
  rw [← sub_pos, height_change]
  have hw := zero_lt_one.trans_le (unit_weight _ h)
  have hh := sub_pos.mpr ht
  positivity

theorem reverse_strict (f : P.Free R) (x m y k : R) (h : f P.unit = 1)
    (ha : 0 < a) (ha' : a < 1) (hne : x ≠ y ∨ m ≠ k) :
    cubic n (boundary f (interp a x y) (interp a m k)) <
      interp a (cubic n (boundary f x m)) (cubic n (boundary f y k)) := by
  rw [reverse_gap]
  apply gap_lt ha ha'
  apply add_pos_of_pos_of_nonneg _ (sumSq_nonneg _)
  apply mul_pos _ (zero_lt_one.trans_le (unit_weight _ h))
  apply mul_pos (by positivity)
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem positive_definite (z : P.Pt R) (h : z.f P.unit = 0)
    (ht : z.X^2 + z.M^2 ≤ z.t) (hne : z.f ≠ 0) : 0 < direction n z := by
  by_contra! bad
  have he := energy_nn n ht
  have hc : 0 ≤ penalty 0 z.f := sumSq_nonneg _
  have hp : 0 ≤ padCost (pad z.f) := sumSq_nonneg _
  unfold direction at bad
  have zero {a : R} (ha : a^2 ≤ energy n z) : a = 0 := by
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [bad,ha,hc,hp]) (sq_nonneg _))
  have cheap (i) : cost 0 z.f i = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith only [bad,he,hp,cost_le 0 z.f i]) (sq_nonneg _))
  have plain (i) : residual n (0 : P.Free R) i = 0 := by
    have e := mix_residual n 0 0 (0 : P.Free R) 0 i
    rw [show blend (0 : R) 0 (0 : P.Free R) 0 = 0 by funext; simp [blend,mix]] at e
    simpa [mix] using e
  let y : P.Pt R := {z with f := 0}
  have same : Same n z y := by
    constructor
    · rfl
    · intro c
      have heq : errX z c = 0 := zero (controls n ht c).colX
      rw [heq]; simp [errX,y]
    · intro c
      have heq : errM z c = 0 := zero (controls n ht c).colM
      rw [heq]; simp [errM,y]
    · intro e
      exact (zero (residual_le n ht e)).trans (plain e).symm
    · intro s
      cases s with
      | one => exact h
      | mon w => exact cheap (.mon w)
      | quo w => exact cheap (.quo w)
    · intro i
      have bound : pad z.f i ^ 2 ≤ padCost (pad z.f) :=
        charge _ (fun j => sq_nonneg (pad z.f j)) _
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [bad,he,hc,bound]) (sq_nonneg _))
  exact hne (same.free rfl)

theorem free_strict (z y : P.Pt R) (ha : 0 < a) (ha' : a < 1)
    (h1 : z.f P.unit = 1) (h2 : y.f P.unit = 1)
    (ht : z.X^2 + z.M^2 ≤ z.t) (hx : y.X = z.X) (hm : y.M = z.M) (hb : y.t = z.t)
    (hne : z.f ≠ y.f) :
    cubic n (combine a (1-a) z y) < interp a (cubic n z) (cubic n y) := by
  rw [free_gap n a z y hx hm hb]
  apply gap_lt ha ha'
  apply positive_definite n (combine 1 (-1) z y) _ ht
  · intro eq
    apply hne
    funext i
    apply sub_eq_zero.mp
    simpa [combine, blend, mix, sub_eq_add_neg] using congrFun eq i
  · simp [combine, blend, mix, h1, h2]

end Ordered
end System
end Squares.Digits
