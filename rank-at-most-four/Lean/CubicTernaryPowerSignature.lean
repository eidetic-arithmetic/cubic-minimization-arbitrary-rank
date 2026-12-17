import CubicTernaryOrderGenerator
import CubicSignedNormThreshold
import CubicEmbeddingPresentation
import Mathlib.NumberTheory.NumberField.Norm

namespace CubicTernaryPowerSignature
open NumberField CubicEmbeddingPresentation CubicNormCertificates CubicPrincipalStates CubicOrderBalance
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

noncomputable def powers (p : PowerBasis ℚ K) (h : p.dim=3) : Basis (Fin 3) ℚ K :=
  p.basis.reindex (finCongr h)

theorem at_power (p : PowerBasis ℚ K) (h : p.dim=3) (i : Fin 3) :
    powers p h i=p.gen^i.val := by simp [powers,p.basis_eq_pow]

noncomputable def element (p : PowerBasis ℚ K) (z : Vec) : K :=
  ∑ i,(z i:ℚ) • p.gen^i.val

theorem independent (p : PowerBasis ℚ K) (dim : p.dim=3) (σ : K →+* ℝ) (z : Vec)
    (zero : realValue (σ p.gen) z=0) : z=0 := by
  have value : σ (element p z)=realValue (σ p.gen) z := by
    simp [element,Algebra.smul_def,Fin.sum_univ_three,realValue,mul_comm]
  have e := σ.injective (value.trans (zero.trans σ.map_zero.symm))
  have eq : ∑ i,(z i:ℚ) • powers p dim i=0 := by simpa only [at_power] using e
  have all := Fintype.linearIndependent_iff.mp (powers p dim).linearIndependent _ eq
  funext i; exact_mod_cast all i

theorem trace_real (σ : K →+* ℝ) (τ : K →+* ℂ) (hdeg : Module.finrank ℚ K=3)
    (non : ¬ComplexEmbedding.IsReal τ) (z : K) :
    (Algebra.trace ℚ K z:ℝ)=σ z+2*(τ z).re := by
  let e := embeddings σ τ hdeg non
  have t := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=z)
  rw [← e.sum_comp (fun φ : K →ₐ[ℚ] ℂ => φ z),Fin.sum_univ_three] at t
  change (Algebra.trace ℚ K z:ℂ)=(σ z:ℂ)+τ z+(starRingEnd ℂ) (τ z) at t
  have q := congrArg Complex.re t
  simp at q; linarith

theorem signature (p : PowerBasis ℚ K) (dim : p.dim=3) (integral : IsIntegral ℤ p.gen)
    (σ : K →+* ℝ) (τ : K →+* ℂ) (non : ¬ComplexEmbedding.IsReal τ) :
    ∃ a b c : ℤ,Signature a b c (σ p.gen) (τ p.gen).re |(τ p.gen).im| := by
  let t : 𝓞 K := ⟨p.gen,integral⟩
  let a : ℤ := Algebra.norm ℤ t
  let n : ℤ := Algebra.norm ℤ (1+t)
  let c : ℤ := Algebra.trace ℤ (𝓞 K) t
  have degree := p.finrank.trans dim
  have N (x : 𝓞 K) : ((Algebra.norm ℤ x:ℤ):ℝ)=σ (x:K)*Complex.normSq (τ (x:K)) := by
    rw [←Rat.cast_intCast, Algebra.coe_norm_int,field_norm σ τ degree non]
  have C : (c:ℝ)=σ p.gen+2*(τ p.gen).re := by
    rw [show (c:ℝ)=((Algebra.trace ℤ (𝓞 K) t:ℚ):ℝ) by simp [c],Algebra.coe_trace_int]
    exact trace_real σ τ degree non p.gen
  have A : (a:ℝ)=σ p.gen*((τ p.gen).re^2+(τ p.gen).im^2) := by
    simpa [a,t,Complex.normSq_apply,pow_two] using N t
  have E : (n:ℝ)=(1+σ p.gen)*((1+(τ p.gen).re)^2+(τ p.gen).im^2) := by
    simpa [n,t,Complex.normSq_apply,pow_two] using N (1+t)
  have im : (τ p.gen).im≠0 := by
    intro hz; apply non; apply ComplexEmbedding.isReal_iff.mpr
    apply (RingHom.equivRatAlgHom : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ)).injective
    exact p.algHom_ext (Complex.conj_eq_iff_im.mpr hz)
  refine ⟨a,1+c+a-n,c,abs_pos.mpr im,by simpa only [sq_abs] using A,?_,C,independent p dim σ⟩
  push_cast; rw [sq_abs,C,A,E]; ring

theorem sizes {a b c : ℤ} {θ u v : ℝ} (sig : Signature a b c θ u v) (T : ℕ)
    (hr : |θ|≤(2:ℝ)^T) (hu : |u|≤(2:ℝ)^T) (hv : |v|≤(2:ℝ)^T) :
    |a|≤(2:ℤ)^(3*T+2) ∧ |b|≤(2:ℤ)^(3*T+2) ∧ |c|≤(2:ℤ)^(3*T+2) := by
  let H : ℝ := 2^T
  have one : 1≤H := one_le_pow₀ (by norm_num)
  have mag : 0≤H := zero_le_one.trans one
  have pair (x y : ℝ) (hx : |x|≤H) (hy : |y|≤H) : |x*y|≤H^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul hx hy (abs_nonneg _) mag
  have sq (x : ℝ) (hx : |x|≤H) : x^2≤H^2 := by simpa [pow_two,abs_of_nonneg (mul_self_nonneg x)] using pair x x hx hx
  have lift : H^2≤H^3 := by rw [pow_succ H 2]; exact le_mul_of_one_le_right (sq_nonneg _) one
  have lin : H≤H^2 := by rw [pow_two]; exact le_mul_of_one_le_right mag one
  have N : |u^2+v^2|≤2*H^2 := by rw [abs_of_nonneg (by positivity)]; linarith only [sq u hu,sq v hv]
  have aa := mul_le_mul hr N (abs_nonneg _) mag
  have bb := abs_add_le (2*(θ*u)) (u^2+v^2)
  have cc := abs_add_le θ (2*u)
  have tgt : (2:ℝ)^(3*T+2)=4*H^3 := by rw [pow_add,Nat.mul_comm 3 T,pow_mul]; ring
  have ap : |(a:ℝ)|≤(2:ℝ)^(3*T+2) := by rw [sig.constant,abs_mul,tgt]; nlinarith only [aa,pow_nonneg mag 3]
  have bp : |(b:ℝ)|≤(2:ℝ)^(3*T+2) := by
    rw [sig.linear,abs_neg,tgt,show 2*θ*u+u^2+v^2=2*(θ*u)+(u^2+v^2) by ring]
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at bb
    linarith only [bb,pair θ u hr hu,N,lift]
  have cp : |(c:ℝ)|≤(2:ℝ)^(3*T+2) := by
    rw [sig.quadratic,tgt]; rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at cc
    linarith only [cc,hr,hu,lin,lift,mag]
  exact ⟨by exact_mod_cast ap,by exact_mod_cast bp,by exact_mod_cast cp⟩
end CubicTernaryPowerSignature
