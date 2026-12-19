import CubicLeast

/-! Scalar actions on leading spaces. This definition allows arbitrary
rotations on the transverse spaces subject to preservation of the
marked form and commutation with the projections. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι β : Type} {f : Marked ι} {x y q a u : Space ι} {P Q : Space ι → Prop}

theorem Conic.pieces [Fintype β] (h : Conic P q) (g : Op ι)
    (L : β → Op ι) (t : Space β) (ht : ∀ i, 0 < t i)
    (he : ∀ ⦃x⦄, P x → ∀ i, Q (L i x))
    (hg : ∀ ⦃x⦄, P x → ∑ i, t i • L i x = g x) : Conic Q (g q) := by
  obtain ⟨b⟩ := h
  refine ⟨b.Ind × β,inferInstance,fun j => L j.2 (b.ray j.1),
    fun j => b.t j.1 * t j.2,fun j => he (b.good _) _,fun j => mul_pos (b.pos _) (ht _),?_⟩
  conv_rhs => rw [← b.eq,emit_apply,map_sum]
  rw [emit_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← hg (b.good i),Finset.smul_sum]
  simp only [smul_smul]

namespace Cover
variable [Fintype β] {c : Cover f β} {g : Op ι} {t r : Space β}

structure Action (c : Cover f β) (g : Op ι) (t : Space β) : Prop where
  time : ∀ x, f.time (g x) = f.time x
  preserves : ∀ x y z, f.B (g x) (g y) (g z) = f.B x y z
  left : ∀ x, g (c.rest x) = c.rest x
  right : ∀ x, c.rest (g x) = c.rest x
  pos : ∀ i, 0 < t i
  high : ∀ i x, g ((c.d i).A x) = t i • (c.d i).A x
  high' : ∀ i x, (c.d i).A (g x) = t i • (c.d i).A x
  low : ∀ i x, g ((c.d i).Y x) = (c.d i).Y (g x)

/-- Reciprocal targets attained up to ordinary multiplicative constants. -/
def Fits (r t : Space β) : Prop :=
  ∀ i, Lim (r i * t i) ∧ Lim (r i * t i)⁻¹

variable [Fintype ι]

omit [Fintype β] in
theorem real (c : Cover f β) (i) : (c.d i).Real :=
  ⟨(c.alg i).1.std,(c.alg i).2.std⟩

theorem Action.block (h : c.Action g t) (ha : f.Axis u) (hx : f.Null u x) (i) :
    g ((c.d i).block x) = t i • (c.d i).block x := by
  rw [Split.block_apply,ha.transverse (c.sep i) hx,add_zero,h.high]

theorem Action.project (h : c.Action g t) (ha : f.Axis u) (hx : f.Null u x) (i) :
    (c.d i).block (g x) = t i • (c.d i).block x := by
  rw [Split.block_apply,h.high',← h.low,ha.transverse (c.sep i) hx,
    map_zero,add_zero,Split.block_apply,ha.transverse (c.sep i) hx,add_zero]

def weights {β : Type} (t : Space β) : Space (Option β) := fun j => j.elim 1 t
omit [Fintype ι] in
theorem Action.pos' (h : c.Action g t) : ∀ i, 0 < weights t i := by
  rintro (_|i)
  · exact zero_lt_one
  · exact h.pos _

theorem Action.piece (h : c.Action g t) (ha : f.Axis u) (hx : f.Null u x) (i) :
    g (c.piece i x) = weights t i • c.piece i x := by
  cases i with
  | some i => exact h.block ha hx i
  | none => exact (h.left _).trans (one_smul _ _).symm

theorem Action.rays (h : c.Action g t) (ha : f.Axis u) (hq : Depth f P q u)
    (hc : Conic P q) : Conic (c.Rays P) (g q) := by
  apply hc.pieces g c.piece (weights t) h.pos' (fun _ hx i => ⟨i,_,hx,rfl⟩)
  intro v hv
  simp_rw [← h.piece ha (hq.along hv)]
  rw [← map_sum,c.pieces]

theorem Action.tilt (h : c.Action g t) (ha : f.Axis u) (hq : Depth f P q u)
    (hg : StdMap g) (ht : StdV t) : Tilt f (c.Rays P) g := by
  refine ⟨hg,h.preserves,?_⟩
  rintro _ ⟨i,y,hy,rfl⟩
  refine ⟨weights t i,?_,(h.pos' _).ne',h.piece ha (hq.along hy) i⟩
  cases i with
  | some j => exact ht _
  | none => exact Std.one

end Cover
#print axioms Cover.Action.rays
end CubicMin
