import CubicExplicitExceptionProgram

/-! The frame algorithm is a consequence of the numerical subspace theorem alone. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine


theorem cost_program {A : Context} {k r : A → ℕ} (hk : Knows A k) (hr : Knows A r) :
    Knows A (fun p => frameCost (k p) (r p)) := by
  simp only [frameCost,Pivot.cost,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  exact ((Reads.const 2).mul ((Reads.const 2).pow (hr.succ.add hk.succ))).pow
    (hr.succ.mul (Reads.const 2))

def frameTable (f g : ℕ × ℕ → ℕ) (k r : ℕ) :=
  (frameCost k r,fieldList (g (k,f (k,r))))

theorem frameTable_comp {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable₂ (frameTable f g) := by
  refine Computable.to₂ (f := fun p : ℕ × ℕ => frameTable f g p.1 p.2) ?_
  apply to_comp
  have h := know_id (ℕ × ℕ)
  exact (cost_program h.fst h.snd).pair ((h.fst.pair (h.map hf)).map hg).fields

theorem effective_frames (A : EffectiveSubspace.Statement) (D : Dialect) :
    Nonempty (Frames.Effective D) := by
  obtain ⟨f,hf,ht⟩ := trial_table D
  obtain ⟨g,hg,hc⟩ := cover_table D
  have he (k r) := hc (k,f (k,r))
  refine ⟨frameTable f g,frameTable_comp hf hg,fun k r => Pivot.cost_pos _ _ _,
    fun k r => (he k r).distinct,fun k r => (he k r).proper,?_⟩
  exact fun k r _ hx hv => columns A (ht (k,r)) hx ((he k r).free hv)

#print axioms effective_frames
end CubicMin.Explicit
