import CubicPolynomial

/-! Restriction to an integral affine parametrization. A slice is
saturated in its affine hull. Only nonconstant inequalities contribute
a wall to the recession cone. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {n k : ℕ}

structure Slice (n k : ℕ) where
  o : Space (Fin n)
  M : MapV (Fin k) (Fin n)
  origin : ZedV o
  int : ZMap M
  inj : Function.Injective M
  primitive : Primitive M

namespace Slice
open scoped Classical
variable (s : Slice n k) (p : Input n)

def atPoint (x : Space (Fin k)) : Space (Fin n) := s.o + s.M x
def line : MapV (Fin k) (Index n) := hor.comp s.M

theorem line_apply (x : Space (Fin k)) : s.line x = hor (s.M x) := rfl
theorem lift (x : Space (Fin k)) : aff (s.atPoint x) = aff s.o + s.line x := by
  funext i;cases i <;> simp [line_apply,atPoint]

theorem rat_line : RatMap s.line := fun _ hx => (s.int.rat hx).hor
theorem integral {x : Space (Fin k)} (hx : ZedV x) : ZedV (s.atPoint x) :=
  s.origin.add (s.int hx)

theorem zed_iff (x : Space (Fin k)) : ZedV (s.atPoint x) ↔ ZedV x := by
  refine ⟨fun h => s.primitive ?_,s.integral⟩
  simpa only [atPoint,add_sub_cancel_left] using h.sub s.origin

def normal (w : Wall n) := w.form.comp s.M
theorem int_normal (w : Wall n) : IntL (s.normal w) :=
  fun i => w.integral.eval (s.int (unitV_zed i))

def Active := {j : Fin p.walls.length // s.normal (p.walls.get j) ≠ 0}

instance : Fintype (s.Active p) := by unfold Active;infer_instance

def model : Model (Fin k) (s.Active p) where
  B := triPull p.tensor.B s.line s.line s.line
  A := (3 : ℝ*) • ((p.tensor.B (aff s.o)).compl₁₂ s.line s.line)
  L := (3 : ℝ*) • (p.tensor.B (aff s.o) (aff s.o)).comp s.line
  c := p.eval s.o
  wall j := s.normal (p.walls.get j.val)
  swap _ _ _ := p.tensor.swap ..
  swap' _ _ _ := p.tensor.swap' ..
  sym x y := congrArg (fun t => (3 : ℝ*) * t) (p.tensor.swap' (aff s.o) (s.line x) (s.line y))
  realB := p.tensor_rat.real.2.pull s.rat_line.std s.rat_line.std s.rat_line.std
  realA := fun _ _ hx hy => (Std.ofNat 3).mul
    (p.tensor_rat.real.2 s.origin.std.aff (s.rat_line.std hx) (s.rat_line.std hy))
  realL := fun _ hx => (Std.ofNat 3).mul
    (p.tensor_rat.real.2 s.origin.std.aff s.origin.std.aff (s.rat_line.std hx))
  realc := p.tensor_rat.real.2 s.origin.std.aff s.origin.std.aff s.origin.std.aff
  realW j := (s.int_normal (p.walls.get j.val)).rat.std


theorem tensor_value (x y z : Space (Index n)) (hx : RatV x) (hy : RatV y) (hz : RatV z) :
    RatVal (p.tensor.B x y z) := by
  rw [Trilin.expand]
  exact RatVal.sum fun l _ => RatVal.sum fun j _ => RatVal.sum fun i _ =>
    (hz l).mul ((hy j).mul ((hx i).mul (p.tensor_rat.2 i j l)))

theorem rational : (s.model p).RationalData := by
  have ha := s.origin.rat.aff
  have h3 : RatVal 3 := ⟨3, by norm_num⟩
  refine ⟨fun _ _ _ hx hy hz => ?_,fun _ _ hx hy => ?_,fun _ hx => ?_,?_⟩
  · exact tensor_value p _ _ _ (s.rat_line hx) (s.rat_line hy) (s.rat_line hz)
  · exact h3.mul (tensor_value p _ _ _ ha (s.rat_line hx) (s.rat_line hy))
  · exact h3.mul (tensor_value p _ _ _ ha ha (s.rat_line hx))
  · exact tensor_value p _ _ _ ha ha ha

theorem walls_integral : (s.model p).IntegralWalls := fun _ => s.int_normal _

theorem objective (x : Space (Fin k)) : (s.model p).F x = p.eval (s.atPoint x) := by
  let B := p.tensor.B
  let a := aff s.o
  let v := s.line x
  change B v v v + 3 * B a v v + 3 * B a a v + B a a a = _
  rw [Input.eval,s.lift]
  change _ = B (a+v) (a+v) (a+v)
  have h1 (u w) := p.tensor.swap v u w
  have h2 (u) := p.tensor.swap' u v a
  simp only [map_add,LinearMap.add_apply,B,h1 a,h2]
  ring

theorem translate (w : Wall n) (x : Space (Fin k)) :
    w.atPoint (s.atPoint x) = w.atPoint s.o + s.normal w x := w.translate _ _

theorem feasible_move (ha : p.admissible s.o) {x} (hx : (s.model p).K x) :
    p.admissible (s.atPoint x) := by
  intro w hw
  rw [s.translate]
  apply add_nonneg (ha w hw)
  by_cases he : s.normal w = 0
  · rw [he];exact le_rfl
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  exact hx ⟨j,he⟩

theorem grid_lower (ha : p.admissible s.o) (hb : p.bounded) : (s.model p).GridLower := by
  obtain ⟨b,hb,he⟩ := p.lower hb
  refine ⟨b,hb, fun x hx hv => ?_⟩
  rw [s.objective]
  exact he (s.integral hx) (s.feasible_move p ha hv)

theorem reaches (z : ℤ) {x} (hx : ZedV x) (ha : p.admissible (s.atPoint x))
    (hb : (s.model p).F x ≤ (z : ℝ*)) : p.reaches z := by
  rw [s.objective] at hb
  exact (p.reaches_iff z).mpr ⟨_,s.integral hx,ha,hb⟩

end Slice

#print axioms Slice.objective
#print axioms Slice.grid_lower
end CubicMin
