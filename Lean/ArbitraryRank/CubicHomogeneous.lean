import CubicRadical
import CubicAlgebraic

/-! Homogenization, using three times the objective so that its
directional derivative is a single contraction of the marked tensor. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {x y v : Space ι} {w : Space (Option ι)} {t : ℝ*}

def spatial : MapV (Option ι) ι := LinearMap.pi fun i => coord (some i)
def pack (t : ℝ*) (x : Space ι) : Space (Option ι) := fun i => i.elim t x

@[simp] theorem pack_none (t : ℝ*) (x : Space ι) : pack t x none = t := rfl
@[simp] theorem pack_some (t : ℝ*) (x : Space ι) (i : ι) : pack t x (some i) = x i := rfl
@[simp] theorem spatial_pack (t : ℝ*) (x : Space ι) : spatial (pack t x) = x := rfl
@[simp] theorem pack_spatial (w : Space (Option ι)) : pack (w none) (spatial w) = w := by
  funext i;cases i <;> rfl
theorem spatial_apply (w : Space (Option ι)) (i : ι) : spatial w i = w (some i) := rfl

def hor : MapV ι (Option ι) where
  toFun := pack 0
  map_add' := by
    intro x y;funext j;cases j <;> simp
  map_smul' := by
    intro a x;funext j;cases j <;> simp

def aff (x : Space ι) : Space (Option ι) := pack 1 x
@[simp] theorem hor_none (x : Space ι) : hor x none = 0 := rfl
@[simp] theorem hor_some (x : Space ι) (i : ι) : hor x (some i) = x i := rfl
@[simp] theorem aff_none (x : Space ι) : aff x none = 1 := rfl
@[simp] theorem aff_some (x : Space ι) (i : ι) : aff x (some i) = x i := rfl
@[simp] theorem spatial_hor (x : Space ι) : spatial (hor x) = x := rfl
@[simp] theorem spatial_aff (x : Space ι) : spatial (aff x) = x := rfl

theorem pack_split (w : Space (Option ι)) :
    w = (w none) • aff (0 : Space ι) + hor (spatial w) := by
  funext j;cases j <;> simp [spatial_apply]

theorem aff_sub (x y : Space ι) : aff x - hor y = aff (x-y) := by
  funext i;cases i <;> simp

theorem StdV.aff (h : StdV x) : StdV (CubicMin.aff x) := by
  rintro (_|i)
  · exact Std.one
  · exact h i

theorem LimV.aff (h : LimV x) : LimV (CubicMin.aff x) := by
  rintro (_|i)
  · exact Lim.one
  · exact h i

theorem AlgV.hor (h : AlgV x) : AlgV (CubicMin.hor x) := by
  rintro (_|i)
  · exact Alg.zero
  · exact h i

theorem RatV.spatial (h : RatV w) : RatV (CubicMin.spatial w) := fun i => h (some i)

def symmetricTri (F : Space ι → Space ι → Space ι → ℝ*)
    (h1 : ∀ x y z, F x y z = F y x z)
    (h2 : ∀ x y z, F x y z = F x z y)
    (ha : ∀ x u y z, F (x+u) y z = F x y z + F u y z)
    (hs : ∀ t x y z, F (t • x) y z = t * F x y z) : Trilin ι where
  toFun x := {
    toFun y := {
      toFun := F x y
      map_add' := by
        intro z u;rw [h2,h1,ha,h1 z,h1 u,h2 x z,h2 x u]
      map_smul' := by
        intro t z;rw [h2,h1,hs,h1 z,h2 x z];rfl }
    map_add' := by
      intro y u;apply LinearMap.ext;intro z
      change F x (y+u) z = F x y z + F x u z
      rw [h1,ha,h1 y,h1 u]
    map_smul' := by
      intro t y;apply LinearMap.ext;intro z
      change F x (t • y) z = t * F x y z
      rw [h1,hs,h1 y] }
  map_add' := fun x u => LinearMap.ext fun y => LinearMap.ext fun z => ha x u y z
  map_smul' := fun t x => LinearMap.ext fun y => LinearMap.ext fun z => hs t x y z

namespace Model
variable (p : Model ι κ)

def polarized (u v w : Space (Option ι)) : ℝ* :=
  3 * p.B (spatial u) (spatial v) (spatial w) +
  u none * p.A (spatial v) (spatial w) + v none * p.A (spatial u) (spatial w) +
  w none * p.A (spatial u) (spatial v) +
  u none * v none * p.L (spatial w) + u none * w none * p.L (spatial v) +
  v none * w none * p.L (spatial u) + 3 * u none * v none * w none * p.c

theorem polarized_swap (u v w : Space (Option ι)) : p.polarized u v w = p.polarized v u w := by
  rw [polarized,polarized,p.swap (spatial u),p.sym (spatial u) (spatial v)]
  ring

theorem polarized_swap' (u v w : Space (Option ι)) : p.polarized u v w = p.polarized u w v := by
  rw [polarized,polarized,p.swap' (spatial u),p.sym (spatial v) (spatial w)]
  ring

def marked : Marked (Option ι) where
  time := coord none
  B := symmetricTri p.polarized p.polarized_swap p.polarized_swap'
    (by
      intro x u y z
      simp only [polarized,map_add,Pi.add_apply,LinearMap.add_apply]
      ring)
    (by
      intro t x y z
      simp only [polarized,map_smul,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul]
      ring)
  swap := p.polarized_swap
  swap' := p.polarized_swap'

@[simp] theorem marked_time (u : Space (Option ι)) : p.marked.time u = u none := rfl

theorem marked_B (u v w : Space (Option ι)) : p.marked.B u v w = p.polarized u v w := rfl

theorem marked_aff (x : Space ι) : p.marked.B (aff x) (aff x) (aff x) = 3*p.F x := by
  simp only [marked_B,polarized,spatial_aff,aff_none,F,C,Q]
  ring

theorem marked_polar (v : Space ι) (t : ℝ*) (x : Space ι) :
    p.marked.B (hor v) (pack t x) (pack t x) = p.H v x + t*p.J v x + t^2*p.L v := by
  simp only [marked_B,polarized,spatial_pack,pack_none,spatial_hor,hor_none,H,J]
  ring

theorem marked_g (v x : Space ι) : p.marked.B (hor v) (aff x) (aff x) = p.g v x := by
  simp [aff,marked_polar,g]

theorem marked_hor (v x y : Space ι) : p.marked.B (hor v) (hor x) (hor y) = 3*p.B v x y := by
  simp [marked_B,polarized]

variable {p}
theorem Orth.marked (h : p.Orth v x) (u : Space (Option ι)) :
    p.marked.B (hor v) (hor x) u = 0 := by
  simp [marked_B,polarized,h.1,h.2]

theorem RationalData.polarized (h : p.RationalData) {u v w : Space (Option ι)}
    (hu : RatV u) (hv : RatV v) (hw : RatV w) : RatVal (p.polarized u v w) := by
  have h3 : RatVal 3 := ⟨3,by norm_num⟩
  unfold Model.polarized
  repeat' first | apply RatVal.add | apply RatVal.mul
  all_goals first | exact h3 | exact hu _ | exact hv _ | exact hw _ | apply h.1 | apply h.2.1 | apply h.2.2.1 | exact h.2.2.2
  all_goals first | exact hu.spatial | exact hv.spatial | exact hw.spatial

theorem RationalData.marked [Fintype ι] (h : p.RationalData) : p.marked.Rational :=
  ⟨fun i => (unitV_zed i).rat none,
    fun i j k => h.polarized (unitV_zed i).rat (unitV_zed j).rat (unitV_zed k).rat⟩

end Model
end CubicMin
