import CubicSupply
import CubicLogRows

/-! The single-unit construction always satisfies the row condition
in LogEnvelope. This argument does not require a normal coefficient
field, an explicit presentation of its unit group or the selection
of a multiplicatively independent set of logarithms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι β : Type} [Fintype ι] [Fintype β]
  {L : Layout ι β} {M : β → β → ℝ}

theorem Layout.Arises.envelope (h : L.Arises M) (hm : Function.Surjective (logMap M)) :
    LogEnvelope (realOp M) := by
  obtain ⟨D,_,u,hd,hu,rfl⟩ := h
  refine ⟨realOp_inj hm,Emb D,inferInstance,fun σ => L.mixer (liftEmb σ),
    fun σ => realH (lg (σ u) + lg (σ u)),?_,?_⟩
  · exact fun σ => Layout.preserves (Z := L.orbitUnit u) (hd.orbit_norm hu)
      (L.orbit_ne hu) (liftEmb σ)
  · let N : Op β := ∑ σ : Emb D, realH (lg (σ u) + lg (σ u)) • L.mixer (liftEmb σ)
    suffices he : Layout.matrix (L.orbitUnit u) = N by
      intro x
      rw [show realOp _ = N from he]
      simp only [N,LinearMap.sum_apply,LinearMap.smul_apply]
    apply MapV.ext_units
    intro i
    funext k
    rw [Layout.matrix,realOp_unit,logSq]
    change realH (L.logs u k i + L.logs u k i) = _
    rw [L.logs_eq hu,← Finset.sum_add_distrib,map_sum]
    simp only [N,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Layout.mixer,realOp_unit]
    exact Finset.sum_congr rfl fun σ _ => by rw [← add_mul,map_mul]

variable {f : Marked ι} {F : Tensor ι} {c : Cover f β}

theorem basis_envelope (h : Assigned L F c) : LogEnvelope (realOp (basisFor h).M) :=
  (basisFor_arises h).envelope (basisFor h).onto

theorem basis_log (h : Assigned L F c) (i) : IsRealLog (mat (realOp (basisFor h).M) i) := by
  rw [mat,realOp_unit]
  exact ⟨_,rfl,((basisFor h).pairs i.2).pos.alg i.1⟩

theorem basis_transfer (h : Assigned L F c) (S : RealLogIndependence)
    {x v} (hv : RatV v) (he : realOp (basisFor h).M x = v) :
    hull x = hull (realOp (basisFor h).M v) :=
  (basis_envelope h).transfer S (basis_log h) hv he

#print axioms basis_envelope
#print axioms basis_transfer
end CubicMin.Galois
