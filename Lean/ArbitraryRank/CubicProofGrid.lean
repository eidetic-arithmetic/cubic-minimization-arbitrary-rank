import CubicProofRelation
import CubicProofWeight

/-! From finite kernel tests to all integral points, expressed at the hidden logarithm matrix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m v c : ℕ} {M : Op (Fin m)} {l : Form (Fin m)} {a : ℝ*}
  {x : Space (Fin m)}

theorem Cert.all (hc : Cert v (weights M l) a c) (hm : LogEntries M) (hl : IntL l)
    (ha : Alg a) (hp : 0 < a) (W : Submodule ℝ* (Space (Fin m)))
    (ht : ∀ y, ZedV y → Box c y → y ∈ plane m v → l (M y) = 0 → y ∈ W)
    (hz : ZedV x) (hv : x ∈ plane m v) (he : l (M x) = 0) : x ∈ W := by
  obtain ⟨z,rfl⟩ := hz.exact
  refine hc.kernel_rule (weights_alg hm hl) (weights_pos _ _) ha hp W ?_ z hv ?_
  · intro u hu hv he
    refine ht _ (zvec_zed _) hu hv (exponential_strict.injective ?_)
    rw [← weights_word,he,exponential_zero]
  · rw [weights_word,he,exponential_zero]

theorem Cert.one (hc : Cert v (weights M l) a c) (hm : LogEntries M) (hl : IntL l)
    (ha : Alg a) (hp : 0 < a) (hz : ZedV x) (hv : x ∈ plane m v) (he : exponential (l (M x)) = a) :
    ∃ r, ZedV r ∧ Box c r ∧ r ∈ plane m v ∧ exponential (l (M r)) = a := by
  obtain ⟨z,rfl⟩ := hz.exact
  obtain ⟨r,hr,hrv,he'⟩ := hc.affine_rule (weights_alg hm hl) (weights_pos _ _)
    ha hp z hv (by rw [weights_word,he])
  exact ⟨_,zvec_zed r,hr,hrv,(weights_word ..).symm.trans he'⟩

def Stable (M : Op (Fin m)) (v c : ℕ) :=
  Cert v (weights M 0) 1 c ∧ ∀ x, ZedV x → Box c x → x ∈ plane m v → M x ∈ plane m v

theorem int_zero (m : ℕ) : IntL (0 : Form (Fin m)) := fun _ => ⟨0,by simp⟩

theorem Stable.invariant (hs : Stable M v c) (hm : LogEntries M) : Invariant M (plane m v) := by
  suffices plane m v ≤ (plane m v).comap M from fun _ hx => this hx
  exact on_grid (rational m v) fun x hz hx =>
    hs.1.all hm (int_zero m) Alg.one one_pos _ (fun y hy hb hv _ => hs.2 y hy hb hv) hz hx rfl

theorem stable_eventually (hm : LogEntries M) (hv : Invariant M (plane m v)) :
    ∃ b, ∀ c ≥ b, Stable M v c := by
  obtain ⟨b,hb⟩ := cert_exists v (weights_alg hm (int_zero m)) Alg.one
  exact ⟨b,fun c hc => ⟨hb c hc,fun _ _ _ hx => hv hx⟩⟩

#print axioms Cert.all
#print axioms Cert.one
#print axioms Stable.invariant
#print axioms stable_eventually
end CubicMin.Machine.Powers
