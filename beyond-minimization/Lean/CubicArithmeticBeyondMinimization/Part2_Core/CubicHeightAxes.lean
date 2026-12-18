import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightProduct
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightRows

/-! The coordinate substitution, linear traces, and the two explicitly expanded cubic costs. -/

set_option autoImplicit false
namespace CubicMin.Height
open CubicMin.Hard CubicMin.Hard.Trip


structure Axes (ι : Type) where
  a : Linear ι
  b : Linear ι
  c : Linear ι

variable {ι : Type}

def three (u : Fin 3 → ℤ) : Trip := ⟨u 0,u 1,u 2⟩

namespace Axes

def plain (e : Fin 3 → ι) : Axes ι := ⟨lin (e 0),lin (e 1),lin (e 2)⟩

def offset (j : ℕ) (e : Fin 3 → ι) : Axes ι :=
  ⟨lit 1 + Text.times (dyad j) (lin (e 0)),
    Text.times (dyad j) (lin (e 1)), Text.times (dyad j) (lin (e 2))⟩

variable (u : Axes ι)

def point (x : ι → ℤ) : Trip :=
  ⟨u.a.read (atOne x),u.b.read (atOne x),u.c.read (atOne x)⟩

def pos : Rows ι := ge u.a ++ ge u.b ++ ge u.c
def tx : Linear ι := Text.times 3 u.a + Text.times 2 u.c
def ty : Linear ι := Text.times 3 u.a + u.b + u.c

def ca : Cube ι :=
  tri u.a u.a u.a + Text.times 2 (tri u.a u.a u.c) - tri u.a u.b u.b -
  Text.times 3 (tri u.a u.b u.c) + tri u.a u.c u.c + tri u.b u.b u.b -
  tri u.b u.c u.c + tri u.c u.c u.c

def cb : Cube ι :=
  tri u.a u.a u.a + tri u.a u.a u.b + tri u.a u.a u.c -
  Text.times 3 (tri u.a u.b u.c) - Text.times 2 (tri u.a u.c u.c) +
  tri u.b u.b u.b + tri u.b u.b u.c + tri u.c u.c u.c

variable (x : ι → ℤ)

@[simp] theorem pos_eval : holds x u.pos ↔ (u.point x).nn := by
  simp [pos,point,nn]

@[simp] theorem tx_eval : u.tx.read (atOne x) = traceA (u.point x) := rfl
@[simp] theorem ty_eval : u.ty.read (atOne x) = traceB (u.point x) := rfl

@[simp] theorem ca_eval : u.ca.read (atCube x) = (u.point x).norm := by
  simp only [ca,Text.read_add,Text.read_sub,Text.read_times,read_tri,point,Trip.norm]
  ring

@[simp] theorem cb_eval : u.cb.read (atCube x) = Second.norm (u.point x) := by
  simp only [cb,Text.read_add,Text.read_sub,Text.read_times,read_tri,point,Second.norm]
  ring

@[simp] theorem plain_eval (e : Fin 3 → ι) :
    (plain e).point x = three (fun i => x (e i)) := rfl

@[simp] theorem offset_eval (j : ℕ) (e : Fin 3 → ι) :
    (offset j e).point x = first j (three (fun i => x (e i))) := by
  simp [point,offset,first,shift,one,three]

end Axes

end CubicMin.Height
