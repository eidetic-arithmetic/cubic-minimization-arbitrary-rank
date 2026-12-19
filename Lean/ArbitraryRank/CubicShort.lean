import CubicRows

/-! Passing from a short basis to the frame comparison. All requested
forms are fixed and algebraic, including in singular pencils. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {f : Marked ι} {T : ℝ*} {x y : Space ι}

/-- A finite-family version of the arithmetic input. The map may depend
on the family. Each requested value may have its own subpower loss. -/
def ShortBasis [Fintype ι] (T : ℝ*) (x : Space ι) : Prop :=
  ∀ (τ : Type) [Fintype τ] (l : τ → Form ι), (∀ i, AlgL (l i)) →
    ∃ (e : IsoV ι ι) (G : Grid), (∀ j, G.On (e (unitV j))) ∧
      ∀ i j, Short T (l i x) (l i (e (unitV j)))

variable [Fintype σ]

def emit (u : σ → Space ι) : MapV σ ι := ∑ i, (coord i).smulRight (u i)

theorem emit_apply (u : σ → Space ι) (a : Space σ) : emit u a = ∑ i, a i • u i := by
  simp only [emit,LinearMap.sum_apply,LinearMap.smulRight_apply,coord_apply]

@[simp] theorem emit_unit (u : σ → Space ι) (i : σ) : emit u (unitV i) = u i := by
  classical
  simp [emit_apply,unitV_eq,ite_smul]

structure Duals (u : σ → Space ι) where
  alg : ∀ i, AlgV (u i)
  read : MapV ι σ
  coeff : AlgMap read
  dual : ∀ i, read (u i) = unitV i

namespace Duals
variable {u : σ → Space ι} (b : Duals u)

theorem read_emit (a : Space σ) : b.read (emit u a) = a := by
  rw [emit_apply,map_sum]
  simp only [map_smul,b.dual,unitV_sum]

include b in
theorem nonzero (i : σ) : u i ≠ 0 := by
  classical
  intro h
  have he := b.dual i
  rw [h,map_zero] at he
  simpa [unitV_eq] using congrFun he i

def residual : Op ι := LinearMap.id - (emit u).comp b.read

theorem residual_apply (x : Space ι) : b.residual x = x - emit u (b.read x) := rfl
theorem alg_residual : AlgMap b.residual := by
  intro x hx
  rw [residual_apply,emit_apply]
  exact hx.sub <| AlgV.sum fun i _ => (b.alg i).smul (b.coeff hx i)

theorem residual_emit (a : Space σ) : b.residual (emit u a) = 0 := by
  rw [residual_apply,b.read_emit,sub_self]

end Duals

namespace Pencil
variable {p : Pencil f σ T}

theorem long_eq (p : Pencil f σ T) (a : Space σ) :
    p.long a = emit p.dir (fun i => a i * p.size i) := (emit_apply ..).symm

theorem of_read (b : Duals p.dir) (ha : ∀ i, Slow T (b.read x i / p.size i))
    (he : SlowV T (b.residual x)) (hx : p.Energy x) : p.Column x := by
  let a := fun i => b.read x i / p.size i
  have hh : x = p.long a + b.residual x := by
    rw [long_eq,b.residual_apply]
    simp only [a,div_mul_cancel₀ _ (p.pos _).ne',add_sub_cancel]
  refine ⟨a,_,hh,ha,he,?_⟩
  have h := hx.sub (p.silent_long a).energy
  rwa [show x - p.long a = b.residual x by conv_lhs => rw [hh,add_sub_cancel_left]] at h

variable [Fintype ι]

theorem Column.read (hx : p.Column x) (b : Duals p.dir) (hs : ∀ i, 1 ≤ p.size i) :
    (∀ i, Slow T (b.read x i / p.size i)) ∧ SlowV T (b.residual x) := by
  obtain ⟨a,e,rfl,ha,he⟩ := hx
  rw [long_eq,map_add,b.read_emit,map_add,b.residual_emit,zero_add]
  refine ⟨fun i => ?_, fun j => (b.alg_residual.std.row j).slow p.height he.1⟩
  rw [Pi.add_apply,add_div,mul_div_cancel_right₀ _ (p.pos i).ne',div_eq_mul_inv]
  exact (ha i).add p.height (((b.coeff.std.row i).slow p.height he.1).mul
    ((p.height.slow Lim.one).of_le (inv_nonneg.mpr (p.pos i).le) (inv_le_one_of_one_le₀ (hs i))))

theorem get_frame (hf : f.Rational) (b : Duals p.dir) (hs : ∀ i, 1 ≤ p.size i)
    (hx : p.Column x) (hh : ShortBasis T x) : ∃ (e : IsoV ι ι) (G : Grid), p.Frame e G := by
  let L : σ ⊕ ι ⊕ (σ × ι) → Form ι
    | .inl i => (coord i).comp b.read
    | .inr (.inl j) => (coord j).comp b.residual
    | .inr (.inr (i,j)) => (coord j).comp (f.rows (p.dir i))
  have hl : ∀ i, AlgL (L i) := by
    rintro (i|j|⟨i,j⟩)
    · exact b.coeff.row i
    · exact b.alg_residual.row j
    · exact (hf.rows (b.alg i)).row j
  obtain ⟨e,G,hg,he⟩ := hh _ L hl
  obtain ⟨ha,hr⟩ := hx.read b hs
  refine ⟨e,G,fun j => ?_,hg⟩
  exact of_read b (fun i => (he (.inl i) j).ratio (ha i))
    (fun k => (he (.inr (.inl k)) j).slow (hr k))
    (hx.energy.transfer hf.real fun i k => he (.inr (.inr (i,k))) j)

end Pencil
#print axioms Pencil.get_frame
end CubicMin
