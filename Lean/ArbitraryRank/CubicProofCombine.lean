import CubicProofStep
import CubicRealBox

/-! Combining proofs over an entire finite box and appending a new step whose numerical code is strictly larger than every citation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {T : Rule} {m a v u s b t c : ℕ} {M : Op (Fin m)}
  {U : EffectiveUnits D}

theorem BuildsProof.box {F : Book → Space (Fin m) → Prop} (ht : Grows T) (b : ℕ)
    (h : ∀ x, ZedV x → Box b x → BuildsProof T (fun P => F P x)) :
    BuildsProof T (fun P => ∀ x, ZedV x → Box b x → F P x) := by
  have hh := BuildsProof.every (G := fun P (e : Fin m → RCF.Small b) => F P (RCF.point e))
    ht (fun e => h _ (RCF.point_zed e) (RCF.point_box e))
  refine hh.weaken fun P hp x hx hb => ?_
  obtain ⟨e,rfl⟩ := RCF.point_of hx hb
  exact hp e

theorem EffectiveUnits.append_step
    (h : BuildsProof (U.rule M a) (fun P => U.Step M a P v u s b t c)) :
    BuildsProof (U.rule M a) (fun P => Routes D P v (readSystem D m s).polynomial) := by
  obtain ⟨P,hP,hf⟩ := h
  obtain ⟨r,hr,hv,hu,hs,hb,ht,hc⟩ := make_large P v u s b t c
  have hh : U.rule M a P r := by
    rw [rule,hv,hu,hs,hb,ht,hc]
    exact hf _ (Finset.Subset.refl _)
  refine ⟨_,hP.insert (U.grows _ _) hr hh,fun Q hQ y _ _ hy => ?_⟩
  exact ⟨r,hQ (Finset.mem_insert_self ..),hv,hs.symm ▸ hy⟩

#print axioms BuildsProof.box
#print axioms EffectiveUnits.append_step
end CubicMin.Machine.Powers
