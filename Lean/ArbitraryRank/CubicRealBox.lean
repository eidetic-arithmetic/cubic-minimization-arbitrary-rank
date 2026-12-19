import CubicRealVectors
import CubicStage
import Mathlib.Data.Int.Interval

/-! Represent the integer points of a bounded real box by a
finite tuple of integer intervals. This also supplies finite
integer constants for the matrix ring tests. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ ι : Type} {b : ℕ}

abbrev Small (b : ℕ) := ↥(Finset.Icc (-(b:ℤ)) (b:ℤ))

theorem small_bound (d : Small b) : |(d.val : ℝ*)| ≤ (b : ℝ*) := by
  have hd := abs_le.mpr (Finset.mem_Icc.mp d.property)
  exact_mod_cast hd

theorem small_of {y : ℝ*} (hz : Zed y) (h : |y| ≤ (b : ℝ*)) :
    ∃ d : Small b, (d.val : ℝ*) = y := by
  obtain ⟨n,rfl⟩ := hz
  have he : |n| ≤ (b:ℤ) := by exact_mod_cast h
  exact ⟨⟨n,Finset.mem_Icc.mpr (abs_le.mp he)⟩,rfl⟩

def point (d : ι → Small b) : Space ι := zvec fun i => (d i).val

theorem point_zed (d : ι → Small b) : ZedV (point d) := zvec_zed _
theorem point_box (d : ι → Small b) : Box b (point d) := fun i => small_bound (d i)
theorem point_of {y : Space ι} (hz : ZedV y) (h : Box b y) :
    ∃ d : ι → Small b, point d = y := by
  choose d hd using fun i => small_of (hz i) (h i)
  exact ⟨d,funext hd⟩

def Expr.zbox {f : Space Γ → ℝ*} (a : Expr f) (b : ℕ) :
    Check fun x => Zed (f x) ∧ |f x| ≤ (b : ℝ*) :=
  (Check.any fun i : Small b => (Expr.int i.val).eq a).congr fun _ _ =>
    ⟨fun ⟨d,h⟩ => ⟨⟨_,h.symm⟩,h ▸ small_bound d⟩,fun ⟨hz,h⟩ => small_of hz h⟩

namespace Tuple
variable [Fintype ι] {v : Space Γ → Space ι}

def box (a : Tuple v) (b : ℕ) : Check fun x => Box b (v x) :=
  Check.each fun i => (a.get i).abs.le (Expr.nat b)

def zbox (a : Tuple v) (b : ℕ) : Check fun x => ZedV (v x) ∧ Box b (v x) :=
  (Check.each fun i => (a.get i).zbox b).congr fun _ _ =>
    ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

end Tuple

def Check.allPoints [Fintype ι] [DecidableEq ι] (b : ℕ)
    (r : Space Γ → Space ι → Prop)
    (a : ∀ d : ι → Small b, Check fun x => r x (point d)) :
    Check fun x => ∀ v, ZedV v → Box b v → r x v :=
  (Check.each a).congr fun _ _ => by
    refine ⟨?_,fun h d => h _ (point_zed d) (point_box d)⟩
    intro h v hv hb
    obtain ⟨d,rfl⟩ := point_of hv hb
    exact h d

#print axioms Check.allPoints
end CubicMin.RCF
