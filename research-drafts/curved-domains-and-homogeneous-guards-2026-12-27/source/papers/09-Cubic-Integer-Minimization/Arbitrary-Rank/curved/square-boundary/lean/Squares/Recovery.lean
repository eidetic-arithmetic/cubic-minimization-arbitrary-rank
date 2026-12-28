import Squares.DigitCost

/-!
Recovering the point from bounded observations, without any low-value test.
This also proves injectivity at a fixed base for the free quadratic block.
-/
noncomputable section
namespace Squares.Digits.System
variable {d D : ℕ} {P : System d D} {R : Type} [CommRing R]

def errX (z : P.Pt R) (c : P.Col) := z.f (.inl (c,1)) - z.X*z.f (.inl (c,0))
def errM (z : P.Pt R) (c : P.Col) := z.f (.inl (c,2)) - z.M*z.f (.inl (c,0))
def slack (z : P.Pt R) := z.t - z.X^2 - z.M^2

structure Same (n : R) (z y : P.Pt R) : Prop where
  M : z.M = y.M
  xcol : ∀ c, errX z c = errX y c
  mcol : ∀ c, errM z c = errM y c
  reports : ∀ r, residual n z.f r = residual n y.f r
  initial : ∀ s, first z.f s = first y.f s
  pads : ∀ i, pad z.f i = pad y.f i

variable {n : R} {z y : P.Pt R}

theorem Same.step (h : Same n z y) (i : Fin P.N) (j : Fin (P.N+1)) (s : Start d D) :
    (z.M^2+1) * (table z.f (i.val+1) j.val s - table y.f (i.val+1) j.val s) =
      z.X * table z.f i.val j.val s - y.X * table y.f i.val j.val s := by
  have col : P.cell i.val j.val s = .grid i.castSucc j s := by
    rw [cell, idx_fin, show idx P.N i.val = i.castSucc from idx_fin i.castSucc]
  have a := h.reports (.next i j s)
  have b := h.reports (.cross i j s)
  have c := h.mcol (P.cell (i.val+1) j.val s)
  have e := h.mcol (.aux i j s)
  have f := h.xcol (.grid i.castSucc j s)
  simp only [residual] at a b
  simp only [errM, ← h.M] at c e
  rw [errX, errX] at f
  unfold table at b ⊢
  rw [col]
  linear_combination b - e - z.M * a - z.M * c + f

theorem Same.baseX (h : Same n z y) (one : first z.f .one = 1)
    (baseEq : base z.f = base y.f) : z.X = y.X := by
  have pos : 0 < P.N := by have := P.wide; omega
  have a := h.step ⟨0,pos⟩ 0 .one
  change (z.M^2+1)*(base z.f - base y.f) =
    z.X * first z.f .one - y.X * first y.f .one at a
  rw [baseEq, ← h.initial .one, one, sub_self, mul_one, mul_one, mul_zero] at a
  exact sub_eq_zero.mp a.symm

theorem Same.row0 (h : Same n z y) (j : ℕ) (hj : j ≤ P.N) (s : Start d D) :
    table z.f 0 j s = table y.f 0 j s := by
  induction j with
  | zero => exact h.initial s
  | succ j ih =>
    have a := h.reports (.second false ⟨j,hj⟩ s)
    have b := h.mcol (P.cell 0 j s)
    change table z.f 0 (j+1) s - z.f (.inl (P.cell 0 j s,2)) =
      table y.f 0 (j+1) s - y.f (.inl (P.cell 0 j s,2)) at a
    change z.f (.inl (P.cell 0 j s,2)) - z.M * table z.f 0 j s =
      y.f (.inl (P.cell 0 j s,2)) - y.M * table y.f 0 j s at b
    rw [ih (by omega), h.M] at b
    exact sub_left_injective (sub_left_injective b ▸ a)

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem Same.allRows (h : Same n z y) (hx : z.X = y.X)
    (i : ℕ) (hi : i ≤ P.N) (j : Fin (P.N+1)) (s : Start d D) :
    table z.f i j.val s = table y.f i j.val s := by
  induction i with
  | zero => exact h.row0 _ (by omega) s
  | succ i ih =>
    have he := h.step ⟨i,hi⟩ j s
    change (z.M^2+1) * (table z.f (i+1) j.val s - table y.f (i+1) j.val s) =
      z.X * table z.f i j.val s - y.X * table y.f i j.val s at he
    rw [hx, ih (by omega), sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem Same.values (h : Same n z y) (hx : z.X = y.X) (c : P.Col) :
    z.f (.inl (c,0)) = y.f (.inl (c,0)) := by
  cases c with
  | grid i j s =>
    simpa [table, cell] using h.allRows hx i.val (by omega) j s
  | aux i j s =>
    have he := h.mcol (P.cell (i.val+1) j.val s)
    have hr := h.reports (.next i j s)
    have hv := h.allRows hx (i.val+1) (by omega) j s
    unfold table at hv
    rw [errM, errM, hv, h.M] at he
    rw [residual, residual, sub_left_injective he] at hr
    exact sub_left_injective hr

theorem Same.free (h : Same n z y) (hx : z.X = y.X) : z.f = y.f := by
  funext a
  rcases a with ⟨c,k⟩ | i
  · have h1 := h.xcol c
    have h2 := h.mcol c
    rw [errX, errX, h.values hx, hx] at h1
    rw [errM, errM, h.values hx, h.M] at h2
    match k with
    | 0 => exact h.values hx c
    | 1 => exact sub_left_injective h1
    | 2 => exact sub_left_injective h2
  · exact h.pads i

theorem Same.point (h : Same n z y) (one : first z.f .one = 1)
    (baseEq : base z.f = base y.f) (slackEq : slack z = slack y) : z = y := by
  have hx := h.baseX one baseEq
  have hf := h.free hx
  have hm := h.M
  rw [slack, slack, hx, hm] at slackEq
  have ht := sub_left_injective (sub_left_injective slackEq)
  cases z
  cases y
  congr

end Squares.Digits.System
