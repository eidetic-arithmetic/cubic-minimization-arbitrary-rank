import CubicCenter

/-! A real quadratic which is nonnegative on the lattice of an
integral cone cannot be negative on a free deep point. This includes
strict violations of infinitesimal size and allows real coefficients.
No arithmetic approximation theorem enters this argument. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
open Filter
variable {ι κ : Type} {p : Model ι κ} {y d z : Space ι}

def GridPositive (p : Model ι κ) : Prop :=
  ∀ ⦃v⦄, ZedV v → p.K v → 0 ≤ p.F v

theorem GridPositive.lower (h : p.GridPositive) : p.GridLower :=
  ⟨0,Std.zero,h⟩

variable [Fintype ι] [Fintype κ]

theorem GridLower.quadratic_returns (h : p.GridLower) (hi : p.IntegralWalls)
    (hb : p.B = 0) (hy : p.K y) : p.Returns y := by
  intro v hv hv'
  have hl := h.returns hi (y := 0) (fun _ => Zed.zero) K.zero hv hv'
  have hj : 0 ≤ p.J v y := by
    obtain ⟨u,hu⟩ := trackV y
    apply ((Std.ofNat 2).track.mul (p.realA.onTrack hv.track hu)).nonneg.mpr
    filter_upwards [(p.trackK hu).mp hy] with i hk
    exact h.cross hi hv hv' (hu.std i) hk (by simp [H,hb])
  simp only [g,H,J,hb,LinearMap.zero_apply,map_zero,mul_zero,zero_add] at hl
  rw [g,show p.H v y = 0 by simp [H,hb],zero_add]
  exact add_nonneg hj hl

theorem GridPositive.extendGrid (h : p.GridPositive) (hd : StdV d)
    (hi : p.Inner d) (he : ∀ x (t : ℝ*), p.F (x + t • d) = p.F x) :
    ∀ ⦃v⦄, HIntV v → 0 ≤ p.F v := by
  have hv (v : Space ι) (hz : ZedV v) : 0 ≤ p.F v := by
    obtain ⟨t,m,ht,-,hm,ha⟩ := recurrence d
    have hu : NearV (v + (m - t • d)) v := by simpa using hz.std.near.add ha
    have hk : p.K (v+m) := by
      intro j
      have hl := (p.realW j).eval hu
      rw [← add_sub_assoc,map_sub,map_smul,smul_eq_mul] at hl
      have hh := (ht.mul_std (p.realW j hd) (hi j)).add hl.lim
      simpa only [add_sub_cancel] using hh.pos.le
    obtain ⟨u,hu',hz'⟩ := (hz.hint.add hm).track
    apply (p.nearF hu).nonneg
    rw [← he _ t,add_assoc,sub_add_cancel]
    apply (p.trackF hu').nonneg.mpr
    filter_upwards [(p.trackK hu').mp hk] with i hi'
    exact h (hz' i) hi'
  intro v hz
  obtain ⟨u,hu,hz'⟩ := hz.track
  exact (p.trackF hu).nonneg.mpr (Eventually.of_forall fun i => hv _ (hz' i))

theorem GridLower.quadratic_period (h : p.GridLower) (hi : p.IntegralWalls)
    (hb : p.B = 0) (hy : Free y) (hf : p.EndFlag y d z)
    {w} (hw : p.Flat d w) (x : Space ι) (t : ℝ*) : p.F (x + t • w) = p.F x := by
  have hh := h.center hi hy hf hw (x - shV z)
  rw [add_sub_cancel,show p.H w (x-shV z) = 0 by simp [H,hb]] at hh
  rw [hw.2.F_move,hh,mul_zero,add_zero]

theorem GridPositive.quadratic (h : p.GridPositive) (hi : p.IntegralWalls)
    (hb : p.B = 0) (hy : Free y) (hd : p.Deep y) : 0 ≤ p.F y := by
  by_contra! hn
  have hr := h.lower.quadratic_returns hi hb hd.inner.K
  obtain ⟨d,z,hf⟩ := boundary (h.lower.signs hi) hd hr Lim.zero hn.le
  have ht : Kronecker.Test p.F (y-z) :=
    ⟨fun _ _ hu => p.trackF hu,fun _ _ hu => p.nearF hu,
     h.lower.quadratic_period hi hb hy hf hf.flat,
     h.extendGrid hf.real hf.inside
       (h.lower.quadratic_period hi hb hy hf ⟨hf.dir.2,hf.dir.2⟩)⟩
  exact hn.not_ge (ht.global (hy.shift hf.finite) y)

#print axioms GridPositive.quadratic
end CubicMin.Model
