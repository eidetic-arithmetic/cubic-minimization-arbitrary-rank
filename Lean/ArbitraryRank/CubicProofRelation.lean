import CubicProofConstraint

/-! A certificate for a character equation restricted by integral linear equations. It handles both right-hand side one and arbitrary positive right-hand sides. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m v c : ℕ} {a : ℝ*} {L : Space (Fin m)}

def Cert (v : ℕ) (L : Space (Fin m)) (a : ℝ*) (c : ℕ) :=
  Relation.Test (systemMatrix v L a) c

theorem system_positive (v : ℕ) (hL : ∀ i, 0 < L i) (ha : 0 < a) :
    ∀ i j, 0 < systemMatrix v L a i j := by
  rintro (_|i) (_|j)
  · exact inv_pos.mpr ha
  · exact hL j
  · exact one_pos
  · exact zpow_pos (by norm_num : (0:ℝ*) < 2) _

theorem system_alg (v : ℕ) (hL : AlgV L) (ha : Alg a) :
    ∀ i j, Alg (systemMatrix v L a i j) := by
  rintro (_|i) (_|j)
  · exact ha.inv
  · exact hL j
  · exact Alg.one
  · exact (show Alg (2 : ℝ*) from by simpa only [one_add_one_eq_two] using Alg.one.add Alg.one).zpow _

theorem cert_exists (v : ℕ) (hL : AlgV L) (ha : Alg a) :
    ∃ b, ∀ c ≥ b, Cert v L a c :=
  Relation.eventually_test (system_alg v hL ha)

theorem tail_box {z : Option (Fin m) → ℤ} (h : Relation.Inside c z) : Box c (zvec (tail z)) := by
  intro i
  change |((z (some i) : ℤ) : ℝ*)| ≤ (c : ℝ*)
  exact_mod_cast h (some i)

theorem Cert.kernel_rule (h : Cert v L a c) (hL : AlgV L) (hp : ∀ i, 0 < L i)
    (ha : Alg a) (hq : 0 < a) (W : Submodule ℝ* (Space (Fin m)))
    (ht : ∀ z : Fin m → ℤ, Box c (zvec z) → zvec z ∈ plane m v → Relation.word L z = 1 → zvec z ∈ W)
    (z : Fin m → ℤ) (hv : zvec z ∈ plane m v) (he : Relation.word L z = 1) :
    zvec z ∈ W := by
  have hk := (kernel (v := v) (L := L) hq (attach 0 z)).mpr ⟨by
    change Relation.word L z = a ^ (0:ℤ)
    rw [he,zpow_zero],hv⟩
  have hb := Relation.Test.bound h (system_positive v hp hq) (system_alg v hL ha)
  refine hb.homogeneous none (fun u => zvec (tail u) ∈ W) ?_ ?_ hk rfl
  · intro u hu hi hn
    obtain ⟨he,hm⟩ := (kernel hq _).mp hu
    rw [hn,zpow_zero] at he
    exact ht _ (tail_box hi) hm he
  · intro u w hu hw
    have hy : zvec (tail (u+w)) = zvec (tail u) + zvec (tail w) := by
      funext i
      simp [tail,zvec]
    rw [hy]
    exact W.add_mem hu hw

theorem Cert.affine_rule (h : Cert v L a c) (hL : AlgV L) (hp : ∀ i, 0 < L i)
    (ha : Alg a) (hq : 0 < a) (z : Fin m → ℤ) (hv : zvec z ∈ plane m v) (he : Relation.word L z = a) :
    ∃ r : Fin m → ℤ, Box c (zvec r) ∧ zvec r ∈ plane m v ∧ Relation.word L r = a := by
  have hk := (kernel (v := v) (L := L) hq (attach 1 z)).mpr ⟨by
    change Relation.word L z = a ^ (1:ℤ)
    rw [he,zpow_one],hv⟩
  have hb := Relation.Test.bound h (system_positive v hp hq) (system_alg v hL ha)
  obtain ⟨r,hr,hi,hn⟩ := hb.affine none hk rfl
  obtain ⟨he,hm⟩ := (kernel hq _).mp hr
  rw [hn,zpow_one] at he
  exact ⟨_,tail_box hi,hm,he⟩

#print axioms cert_exists
#print axioms Cert.kernel_rule
#print axioms Cert.affine_rule
end CubicMin.Machine.Powers
