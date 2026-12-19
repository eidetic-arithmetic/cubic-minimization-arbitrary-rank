import CubicLogDirection
import CubicTailFull

/-! The simultaneous approximation theorem. The space of admissible
offsets and of approximating lattice points is computed using only
rational multiplicative relations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {M : Op ι} {x v y : Space ι}

theorem std_preimage (hm : StdMap M) (hi : Function.Injective M) (hx : StdV (M x)) :
    StdV x := by
  obtain ⟨u,hu⟩ := trackV x
  obtain ⟨i,hi'⟩ := (((hm.onTrack hu).eq hx.track).mp rfl).exists
  exact hi hi' ▸ hu.std i

theorem LogEnvelope.dense (h : LogEnvelope M) (S : RealLogIndependence)
    (hl : ∀ i, IsRealLog (mat M i)) (hv : RatV v) (hy : y ∈ hull (M v)) :
    ∃ (t : ℝ*) (m : Space ι), Huge t ∧ HIntV m ∧ m ∈ hull (M v) ∧
      TinyV (M m - t • v - y) := by
  have hm : StdMap M := std_of_mat fun i => by
    obtain ⟨r,hx,-⟩ := hl i
    rw [hx]
    exact Std.real r
  have ho := LinearMap.injective_iff_surjective.mp h.inj
  obtain ⟨q,hq⟩ := ho v
  obtain ⟨w,hw⟩ := ho y
  have he := h.transfer S hl hv hq
  have hh : w ∈ hull q := by
    rw [he]
    exact (h.stable hv).back h.inj (hw.symm ▸ hy)
  have hs : StdV q := std_preimage hm h.inj (hq.symm ▸ hv.std)
  obtain ⟨t,m,ht,hz,hi,ha⟩ := Kronecker.dense_hull hs hh
  refine ⟨t,m,ht,hz,he ▸ hi,?_⟩
  simpa only [map_zero,map_sub,map_smul,hq,hw] using hm.eval ha

#print axioms LogEnvelope.dense
end CubicMin
