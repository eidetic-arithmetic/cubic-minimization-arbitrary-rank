import CubicOrbitLog
import CubicUnitPair

/-! The two non-real slots have the same absolute value. A conjugate
of the distinguished multiplier therefore has logarithm either equal
to the real logarithm in the target block, or minus half that number. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois.Layout
open scoped Classical
variable {ι β : Type} {L : Layout ι β} {z : Scalars β}

theorem NormOne.side (h : L.NormOne z) (i) {j : Fin 3} (hj : j ≠ 0) :
    2 * lg (z i j) = -lg (z i 0) := by
  obtain ⟨k,hp,hs⟩ := L.stable cc i
  have hk := L.distinct (hp.symm.trans (L.fixed i))
  subst k
  obtain ⟨l,hl⟩ := hs j
  have hn : j ≠ l := by
    rintro rfl
    exact hj ((L.real i j).mp hl)
  have hz : l ≠ 0 := by
    rintro rfl
    exact hj (L.separate i (twist_inj cc (hl.trans ((L.real i 0).mpr rfl).symm)))
  have he := h.permute i hj.symm hz.symm hn
  have hc := h.equiv cc _ _ _ _ hp hl
  rw [← hc] at he
  have h0 : z i 0 ≠ 0 := by intro h';simp [h'] at he
  have h1 : z i j ≠ 0 := by intro h';simp [h'] at he
  have ha := norm_ne_zero_iff.mpr ((map_ne_zero embed).mpr h0)
  have hb := norm_ne_zero_iff.mpr ((map_ne_zero embed).mpr h1)
  have hd := congrArg lg he
  simp only [lg,map_mul,cc_apply,norm_mul,Complex.norm_conj,
    Real.log_mul (mul_ne_zero ha hb) hb,Real.log_mul ha hb,map_one,norm_one,Real.log_one] at hd
  unfold lg
  linarith

variable [Fintype β]

theorem NormOne.conjugate (h : L.NormOne z) (g : G) (k) :
    L.row g (fun i => lg (z i 0)) k = 2 * lg (g⁻¹ (z k 0)) := by
  obtain ⟨i,hp,hs⟩ := L.stable g⁻¹ k
  obtain ⟨j,hj⟩ := hs 0
  have hp' : twist g (L.part i) = L.part k := by rw [← hp,twist_inv']
  have hj' : twist g (L.slot i j) = L.slot k 0 := by rw [← hj,twist_inv']
  rw [row_eq hp',h.equiv _ _ _ _ _ hp hj]
  by_cases he : j = 0
  · subst j
    rw [ite_eq_left hj']
  · have hh : twist g (L.slot i 0) ≠ L.slot k 0 :=
      fun e => he (L.separate _ (twist_inj g (hj'.trans e.symm)))
    rw [ite_eq_right hh,h.side _ he,neg_one_mul]

#print axioms NormOne.conjugate
end CubicMin.Galois.Layout
