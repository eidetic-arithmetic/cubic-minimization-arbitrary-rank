import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightSites

/-! An affine system and cubic cost for each size, with the two directions of the decoding equivalence. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard


namespace Encoding

variable {ι : Type}

def top (j m : ℕ) (e : Sites m → ι) : Axes ι :=
  Axes.offset j (fun i => e (topSite m i))

def old (j : ℕ) : (m : ℕ) → (Sites m → ι) → Linear ι
  | 0,e => (top j 0 e).tx
  | m+1,e => (top j m (fun i => e (.inr (.inr i)))).tx

def extra (a b : Axes ι) (x p : Linear ι) : Rows ι :=
  a.pos ++ b.pos ++ ge (a.tx - Text.times 8 x) ++ ge (p - (a.tx-b.ty)) ++ ge (p - (b.ty-a.tx))

def walls (j : ℕ) : (m : ℕ) → (Sites m → ι) → Rows ι
  | 0,e => (top j 0 e).pos ++ ge ((top j 0 e).tx-lit 16)
  | m+1,e =>
    let e' := fun i : Sites m => e (.inr (.inr i))
    walls j m e' ++ extra (top j (m+1) e) (Axes.plain (fun i => e (.inr (.inl i))))
      (top j m e').tx (old j m e')

def cubic (j : ℕ) : (m : ℕ) → (Sites m → ι) → Cube ι
  | 0,e => (top j 0 e).ca
  | m+1,e => (top j (m+1) e).ca +
      (Axes.plain (fun i => e (.inr (.inl i)))).cb +
      cubic j m (fun i => e (.inr (.inr i)))

variable (x : ι → ℤ) (j : ℕ)

theorem top_point (m : ℕ) (e : Sites m → ι) :
    (top j m e).point x = (decode m (fun i => x (e i))).head j := by
  rw [top,Axes.offset_eval,decode_head]

theorem old_point (m : ℕ) (e : Sites m → ι) :
    (old j m e).read (atOne x) = (decode m (fun i => x (e i))).prev j := by
  cases m with
  | zero =>
    rw [old,Axes.tx_eval,top_point]
    rfl
  | succ m =>
    rw [old,Axes.tx_eval,top_point]
    rfl

theorem extra_eval (a b : Axes ι) (u v : Linear ι) :
    holds x (extra a b u v) ↔ (a.point x).nn ∧ (b.point x).nn ∧
      8*u.read (atOne x) ≤ traceA (a.point x) ∧
      |traceA (a.point x)-traceB (b.point x)| ≤ v.read (atOne x) := by
  simp only [extra,holds_append,Axes.pos_eval,holds_ge,Text.read_sub,Text.read_times,
    Axes.tx_eval,Axes.ty_eval,abs_le,and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  omega

theorem walls_eval (m : ℕ) (e : Sites m → ι) :
    holds x (walls j m e) ↔ (decode m (fun i => x (e i))).rows j := by
  induction m with
  | zero =>
    rw [walls,holds_append,Axes.pos_eval,holds_ge,Text.read_sub,Axes.tx_eval,read_lit,
      sub_nonneg,top_point]
    rfl
  | succ m ih =>
    rw [walls,holds_append,ih,extra_eval,top_point,Axes.plain_eval,Axes.tx_eval,
      top_point,old_point]
    rfl

theorem cubic_eval (m : ℕ) (e : Sites m → ι) :
    (cubic j m e).read (atCube x) = (decode m (fun i => x (e i))).value j := by
  induction m with
  | zero =>
    rw [cubic,Axes.ca_eval,top_point]
    rfl
  | succ m ih =>
    rw [cubic,Text.read_add,Text.read_add,ih,Axes.ca_eval,top_point,Axes.cb_eval,Axes.plain_eval]
    rfl

end Encoding

end CubicMin.Height
