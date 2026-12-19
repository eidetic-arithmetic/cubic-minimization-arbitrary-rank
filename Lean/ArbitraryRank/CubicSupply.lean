import CubicListing
import CubicUnitPair
import CubicOrbitLog
import CubicSieve

/-! Discharge the unit supply in the all-rank sieve. No frame input,
effective logarithm estimate, or other Diophantine oracle is used
to obtain the finite transforming sets and their covering property. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
namespace Galois
variable {ι β : Type} [Fintype ι] [Fintype β]
  {f : Marked ι} {F : Tensor ι} {L : Layout ι β} {c : Cover f β}

/-- Keep the orbit formula for the subsequent logarithm calculation. -/
def Layout.Arises (L : Layout ι β) (M : β → β → ℝ) : Prop :=
  ∃ (D : IntermediateField ℚ K) (_ : NumberField D) (u : D),
    L.Over D ∧ u ≠ 0 ∧ M = fun k i => logSq (L.orbitUnit u i) k

/-- Any compatible layout has a complete family of inverse pairs. -/
theorem Assigned.basis (b : Assigned L F c) :
    ∃ a : c.UnitBasis, L.Arises a.M := by
  obtain ⟨D,hD,hd⟩ := L.field
  let : NumberField D := NumberField.mk
  obtain ⟨n,hn,hc⟩ := L.modulus
  obtain ⟨u,hu⟩ := peak D.val hn
  let M := fun k i => logSq (L.orbitUnit u i) k
  have ha : Function.Surjective (logMap M) := by
    intro x
    obtain ⟨y,hy⟩ := hd.onto hu (fun k => x k / 2)
    refine ⟨y,?_⟩
    funext k
    have he : logMap M y k = logMap (L.logs u) y k + logMap (L.logs u) y k := by
      simp only [logMap_apply,M,logSq,Layout.logs,add_mul,Finset.sum_add_distrib]
    rw [he,hy]
    ring
  have hi (σ : Emb D) : Congruent n (σ u⁻¹) ∧ Congruent n (σ u⁻¹)⁻¹ := by
    rw [map_inv₀,inv_inv]
    exact (hu.cong σ).symm
  have hp (i) : ∃ g h, c.Pair (fun k => M k i) g h :=
    b.pair hc (hd.orbit_norm hu.ne i) (hd.orbit_norm (inv_ne_zero hu.ne) i)
      (L.orbit_ne hu.ne i) (L.orbit_inv u i)
      (L.orbit_congr hu.cong i) (L.orbit_congr hi i)
  choose g h he using hp
  exact ⟨⟨M,ha,g,h,he⟩,D,inferInstance,u,hd,hu.ne,rfl⟩

def basisFor (b : Assigned L F c) : c.UnitBasis := b.basis.choose

theorem basisFor_arises (b : Assigned L F c) : L.Arises (basisFor b).M :=
  b.basis.choose_spec

def supply : Supply := fun h => (basisFor h).group

end Galois

variable {n : ℕ} {D : FrameAtlas}

theorem Input.unit_sieve {p : Input n} (hD : D.Lattice) (hb : p.bounded) (z) :
    p.reaches z ↔ ∀ b, p.Survives Galois.listing Galois.supply D z b :=
  sieve _ _ hD hb z

theorem solve_with_units_correct (E : EscapeTest)
    (R : StageEvaluator Galois.listing Galois.supply D) (hD : D.Lattice) (p : Input n) :
    p.correct (solve E R hD p) := solve_correct E R hD p

#print axioms Galois.Assigned.basis
#print axioms Input.unit_sieve
#print axioms solve_with_units_correct
end CubicMin
