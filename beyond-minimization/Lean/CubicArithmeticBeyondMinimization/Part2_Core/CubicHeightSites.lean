import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightAxes
import Mathlib.Data.Fintype.Sum

/-! An explicit set of 6m+3 variable names, with encoding and decoding of the integral tuples. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


def Sites : ℕ → Type
  | 0 => Fin 3
  | m+1 => Fin 3 ⊕ (Fin 3 ⊕ Sites m)

instance siteFintype : (m : ℕ) → Fintype (Sites m)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | m+1 => by
    letI := siteFintype m
    exact inferInstanceAs (Fintype (Fin 3 ⊕ (Fin 3 ⊕ Sites m)))

theorem card_sites (m : ℕ) : Fintype.card (Sites m) = 6*m+3 := by
  induction m with
  | zero => exact Fintype.card_fin 3
  | succ m ih =>
    change Fintype.card (Fin 3 ⊕ (Fin 3 ⊕ Sites m)) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,ih]
    omega

noncomputable def siteEquiv (m : ℕ) : Sites m ≃ Fin (6*m+3) :=
  Fintype.equivFinOfCardEq (card_sites m)

def unpack (w : Trip) : Fin 3 → ℤ
  | 0 => w.a
  | 1 => w.b
  | 2 => w.c

@[simp] theorem three_unpack (w : Trip) : three (unpack w) = w := rfl

def pack : {m : ℕ} → Stack m → Sites m → ℤ
  | _, .base w => unpack w
  | _, .put w y t => Sum.elim (unpack w) (Sum.elim (unpack y) (pack t))

def decode : (m : ℕ) → (Sites m → ℤ) → Stack m
  | 0,x => .base (three x)
  | m+1,x => .put (three (fun i => x (.inl i)))
      (three (fun i => x (.inr (.inl i)))) (decode m fun i => x (.inr (.inr i)))

@[simp] theorem decode_pack {m : ℕ} (s : Stack m) : decode m (pack s) = s := by
  induction s with
  | base w => rfl
  | put w y t ih =>
    exact congrArg (Stack.put w y) ih

def topSite : (m : ℕ) → Fin 3 → Sites m
  | 0,i => i
  | _+1,i => .inl i

theorem decode_head (j m : ℕ) (x : Sites m → ℤ) :
    (decode m x).head j = first j (three (fun i => x (topSite m i))) := by
  cases m <;> rfl

end CubicMin.Height
