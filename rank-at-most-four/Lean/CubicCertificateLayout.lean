import CubicBeyondThree
import Lean.Util.CollectAxioms

namespace CubicCertificateLayout
open CubicDenseEncoding

abbrev Fields (s w : ℕ) := (Fin s → Fin 10 → WInt w) ×
  (Fin s → Fin 3 → Fin 6 → WInt w) × (Fin 3 → Fin 3 → WInt w) × WInt w × (Fin 3 → WInt w)

def fieldsEquiv (s w : ℕ) : Packed s w ≃ Fields s w where
  toFun p := (p.cubics,p.quadratics,p.output,p.value,p.lift)
  invFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
  left_inv p := rfl
  right_inv t := rfl

/-- The named payload count is the exact logarithm of the cardinality of the
actual record that the decoder consumes. -/
theorem layout_card (s w : ℕ) : Nat.card (Packed s w)=2^bitCount s w := by
  rw [Nat.card_congr (fieldsEquiv s w)]
  simp only [Fields,WInt,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ←pow_mul,←pow_add,bitCount]
  congr 1; ring

def wordBits (w : ℕ) (v : WInt w) : Fin (w+2) → Fin 2 := finFunctionFinEquiv.symm v

def word (w : ℕ) (v : Fin (w+2) → Fin 2) : WInt w := finFunctionFinEquiv v

theorem binary_roundtrip (w : ℕ) (v : WInt w) : word w (wordBits w v)=v :=
  finFunctionFinEquiv.apply_symm_apply v

end CubicCertificateLayout

open Lean Elab Command in
run_cmd do
  let claims := [`CubicCertificateLayout.layout_card,`CubicCertificateLayout.binary_roundtrip]
  let (_, result) := ((claims.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in result.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} payload-layout theorems and their transitive axiom dependencies."
