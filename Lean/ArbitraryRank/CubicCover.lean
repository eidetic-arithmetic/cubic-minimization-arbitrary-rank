import CubicAxis
import CubicSplitField
import CubicTiltTest

/-! A finite orthogonal family of separated summands. The residual
projection is included among the pieces, with its own index even
when the family is empty. Projecting rays preserves the common
stationary point and positivity of their polar forms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {P : Space ι → Prop} {x y q a u : Space ι}

structure Cover (f : Marked ι) (β : Type) where
  d : β → Split ι
  alg : ∀ i, (d i).Alg
  sep : ∀ i, f.Separated (d i)
  nz : ∀ i, (d i).block ≠ 0
  orth : ∀ ⦃i j⦄, i ≠ j → ∀ x, (d i).block ((d j).block x) = 0

namespace Cover
variable (c : Cover f β)

/-- Every nonempty algebraic separation contains a whole member. -/
def Full : Prop :=
  ∀ d : Split ι, d.Alg → f.Separated d → d.block ≠ 0 →
    ∃ i, ∀ x, d.block ((c.d i).block x) = (c.d i).block x

theorem alg_block (i) : AlgMap (c.d i).block :=
  fun _ hx => ((c.alg i).1 hx).add ((c.alg i).2 hx)

variable [Fintype β]

def rest : Op ι := LinearMap.id - ∑ i, (c.d i).block
theorem rest_apply (x) : c.rest x = x - ∑ i, (c.d i).block x := by
  simp only [rest,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]

def piece : Option β → Op ι
  | none => c.rest
  | some i => (c.d i).block

theorem pieces (x) : ∑ i, c.piece i x = x := by
  rw [Fintype.sum_option]
  change c.rest x + ∑ i, (c.d i).block x = x
  rw [c.rest_apply,sub_add_cancel]

theorem alg_piece (i) : AlgMap (c.piece i) := by
  cases i with
  | some i => exact c.alg_block i
  | none =>
    intro x hx
    rw [piece,rest_apply]
    exact hx.sub (AlgV.sum fun i _ => c.alg_block i hx)

theorem block_rest (i x) : (c.d i).block (c.rest x) = 0 := by
  classical
  rw [rest_apply,map_sub,map_sum,Finset.sum_eq_single i]
  · rw [Split.block_block,sub_self]
  · exact fun j _ h => c.orth h.symm _
  · simp

theorem idem (i x) : c.piece i (c.piece i x) = c.piece i x := by
  cases i with
  | some i => exact (c.d i).block_block _
  | none =>
    rw [piece,rest_apply _ (c.rest x)]
    simp [c.block_rest]

theorem move (i x y z) : f.B (c.piece i x) y z = f.B x (c.piece i y) z := by
  cases i with
  | some i => exact (c.sep i).factor.move ..
  | none =>
    simp only [piece,rest_apply,map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => (c.sep i).factor.move ..)

theorem last (i x y z) : f.B (c.piece i x) y z = f.B x y (c.piece i z) := by
  rw [f.swap',c.move,f.swap' x]

def Rays (P : Space ι → Prop) (x : Space ι) : Prop :=
  ∃ i y, P y ∧ x = c.piece i y

theorem directions (h : Directions f P a) : Directions f (c.Rays P) a := by
  refine ⟨h.real,h.base,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨i,y,hy,rfl⟩; exact c.alg_piece i (h.alg hy)
  · rintro _ ⟨i,y,hy,rfl⟩
    cases i with
    | some i => exact (c.sep i).factor.time _
    | none =>
      rw [piece,rest_apply,map_sub,map_sum,h.time hy,Finset.sum_eq_zero,sub_zero]
      exact fun i _ => (c.sep i).factor.time _
  · rintro _ ⟨i,y,hy,rfl⟩ v
    have he := h.psd hy (c.piece i v)
    rwa [← c.last, c.move, c.idem, ← c.move] at he
  · rintro _ _ ⟨i,y,hy,rfl⟩ ⟨j,z,hz,rfl⟩ v
    rw [c.last,f.swap,c.last,h.orth hz hy]
  · rintro _ ⟨i,y,hy,rfl⟩
    rw [c.last,(h.psd hy).kernel (h.zero hy)]

end Cover
#print axioms Cover.directions
end CubicMin
