import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardBundleSize

/-! The local relation for one input of the six-norm product test. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Trip

inductive Pin
  | ua | ub | uc | wa | wb | wc | q | t
deriving DecidableEq

instance : Fintype Pin where
  elems := {.ua,.ub,.uc,.wa,.wb,.wc,.q,.t}
  complete i := by cases i <;> decide

inductive Line
  | a | b | c | residue | trace
deriving DecidableEq

instance : Fintype Line where
  elems := {.a,.b,.c,.residue,.trace}
  complete i := by cases i <;> decide

namespace Socket

def u (x : Pin → ℤ) : Trip := ⟨x .ua,x .ub,x .uc⟩

def wire (x : Pin → ℤ) : Wire :=
  ⟨⟨x .wa,x .wb,x .wc⟩, x .q, x .t⟩

def good (x : Pin → ℤ) : Prop := (u x).nn ∧ 1 ≤ (u x).a + (u x).b + (u x).c

def toll (x : Pin → ℤ) := (u x).norm - 1

def links (j : ℕ) (z : ℤ) (x : Pin → ℤ) : Prop :=
  u x = scale (modulus j) (wire x).w ∧
  (wire x).w.c = z + modulus j * (wire x).q ∧ -tr (wire x).w = modulus j * (wire x).t

def put (j : ℕ) (Y : Wire) : Pin → ℤ
  | .ua => (scale (modulus j) Y.w).a
  | .ub => (scale (modulus j) Y.w).b
  | .uc => (scale (modulus j) Y.w).c
  | .wa => Y.w.a
  | .wb => Y.w.b
  | .wc => Y.w.c
  | .q => Y.q
  | .t => Y.t

@[simp] theorem u_put (j : ℕ) (Y : Wire) : u (put j Y) = scale (modulus j) Y.w := rfl
@[simp] theorem wire_put (j : ℕ) (Y : Wire) : wire (put j Y) = Y := rfl

theorem toll_nonneg {x : Pin → ℤ} (h : good x) : 0 ≤ toll x := by
  have := (classify (u x) h.1 (ne_of_gt h.2)).1
  exact sub_nonneg.mpr this

theorem sound {j : ℕ} {z : ℤ} {x : Pin → ℤ}
    (hg : good x) (hl : links j z x) (ht : toll x = 0) :
    (wire x).live (modulus j) z := by
  exact ⟨⟨hl.1 ▸ hg.1,hl.2⟩, by rw [← hl.1]; exact sub_eq_zero.mp ht⟩

theorem complete {j : ℕ} {z : ℤ} {Y : Wire} (h : Y.live (modulus j) z) :
    good (put j Y) ∧ links j z (put j Y) ∧ toll (put j Y) = 0 := by
  let v := scale (modulus j) Y.w
  have hn : v.norm = 1 := h.2
  have hp : v.nn := h.1.1
  refine ⟨⟨hp, ?_⟩,⟨rfl, h.1.2⟩,sub_eq_zero.mpr hn⟩
  change 1 ≤ v.a + v.b + v.c
  unfold nn at hp
  by_contra hz
  unfold norm at hn
  rw [show v.a = 0 by omega, show v.b = 0 by omega, show v.c = 0 by omega] at hn
  norm_num at hn

variable {ι : Type} (p : Pin → ι)

def rows : Rows ι := ge (lin (p .ua)) ++ ge (lin (p .ub)) ++ ge (lin (p .uc)) ++
  ge (lin (p .ua) + lin (p .ub) + lin (p .uc) - lit 1)

def fee : Cube ι :=
  let a := p .ua
  let b := p .ub
  let c := p .uc
  mon a a a + Text.times 2 (mon a a c) - mon a b b - Text.times 3 (mon a b c) +
    mon a c c + mon b b b - mon b c c + mon c c c - num 1

@[simp] theorem holds_rows (x : ι → ℤ) : holds x (rows p) ↔ good (fun i => x (p i)) := by
  simp [rows, good, u, nn, and_assoc]

@[simp] theorem read_fee (x : ι → ℤ) : (fee p).read (atCube x) = toll (fun i => x (p i)) := by
  simp only [fee, Text.read_add, Text.read_sub, Text.read_times, read_mon, read_num, toll, u, norm]
  ring

theorem small_rows {B : ℤ} (h : 4 ≤ B) : small (rows p) B := by
  simp [rows, lin, lit]
  omega

theorem mass_fee : (fee p).mass = 12 := by
  simp [fee, mon, num]

end Socket

end CubicMin.Hard
