import CubicIntegralCoordinates
import Mathlib.NumberTheory.NumberField.Norm
namespace CubicTraceRelations
open NumberField Classical
open scoped NumberField BigOperators
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

noncomputable def gram (x : Fin n → 𝓞 K) (i j : Fin n) : ℤ := Algebra.trace ℤ (𝓞 K) (x i*x j)

theorem entries (x : Fin n → 𝓞 K) (d B : ℕ) (deg : Module.finrank ℚ K=d)
    (bound : ∀ (φ : K →+* ℂ) i,‖φ (x i:K)‖≤(2:ℝ)^B) (i j : Fin n) :
    |gram x i j|≤(d:ℤ)*(2:ℤ)^(2*B) := by
  classical
  have h := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=(x i:K)*(x j:K))
  have tr := Algebra.coe_trace_int (x i*x j)
  change (gram x i j:ℚ)=Algebra.trace ℚ K ((x i:K)*(x j:K)) at tr
  rw [←tr] at h
  have cast : (gram x i j:ℂ)=∑ σ : K →ₐ[ℚ] ℂ,σ ((x i:K)*(x j:K)) := by simpa using h
  have size : ‖(gram x i j:ℂ)‖≤(d:ℝ)*(2:ℝ)^(2*B) := by
    rw [cast]
    apply (norm_sum_le ..).trans
    have edge (φ : K →ₐ[ℚ] ℂ) : ‖φ ((x i:K)*(x j:K))‖≤(2:ℝ)^(2*B) := by
      rw [map_mul,norm_mul,two_mul,pow_add]
      exact mul_le_mul (bound φ.toRingHom i) (bound φ.toRingHom j) (norm_nonneg _) (by positivity)
    exact (Finset.sum_le_sum (fun φ _ => edge φ)).trans_eq (by simp [AlgHom.card,deg])
  rw [Complex.norm_intCast] at size; exact_mod_cast size

theorem separates (x : Fin n → K) (ind : LinearIndependent ℂ (fun φ : K →+* ℂ => φ ∘ x)) (w : K)
    (zero : ∀ j,Algebra.trace ℚ K (w*x j)=0) : w=0 := by
  classical
  have all : ∑ φ : K →ₐ[ℚ] ℂ,φ w • (φ.toRingHom ∘ x)=0 := by
    ext j
    have h := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=w*x j)
    simpa [zero,Finset.sum_apply] using h.symm
  have ii : LinearIndependent ℂ (fun φ : K →ₐ[ℚ] ℂ => φ.toRingHom ∘ x) := ind.comp _ RingHom.equivRatAlgHom.symm.injective
  let φ : K →ₐ[ℚ] ℂ := Classical.choice (Fintype.card_pos_iff.mp (by rw [AlgHom.card]; exact Module.finrank_pos))
  have hw := Fintype.linearIndependent_iff.mp ii (fun e => e w) all φ
  exact φ.injective (hw.trans φ.map_zero.symm)

theorem kernel (x : Fin n → 𝓞 K) (ind : LinearIndependent ℂ (fun φ : K →+* ℂ => φ ∘ fun i => (x i:K)))
    (a : Fin n → ℤ) : (∀ i,CubicShortKernel.pair (gram x i) a=0) ↔ ∑ j,(a j:K)*(x j:K)=0 := by
  let w := ∑ j,(a j:K)*(x j:K)
  have eq (i) : ((CubicShortKernel.pair (gram x i) a:ℤ):ℚ)=Algebra.trace ℚ K (w*(x i:K)) := by
    simp only [w,CubicShortKernel.pair,Int.cast_sum,Int.cast_mul,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [show (gram x i j:ℚ)=Algebra.trace ℚ K ((x i:K)*(x j:K)) from Algebra.coe_trace_int (x i*x j)]
    rw [show (a j:K)*(x j:K)*(x i:K)=(a j:ℚ) • ((x i:K)*(x j:K)) by simp [Algebra.smul_def]; ring]
    simp [mul_comm]
  constructor
  · intro h; apply separates _ ind w; intro i; rw [←eq,h]; simp
  · intro h i; have z : (CubicShortKernel.pair (gram x i) a:ℚ)=0 := by rw [eq,show w=0 from h]; simp
    exact_mod_cast z
end CubicTraceRelations
