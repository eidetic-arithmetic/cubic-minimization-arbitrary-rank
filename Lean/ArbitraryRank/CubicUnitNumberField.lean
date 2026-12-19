import CubicMonomialTable
import CubicUnitBounds
import CubicCharacters
import CubicNumbers
import Mathlib.NumberTheory.NumberField.Basic

/-! Each algebraic power row is a table of unit monomials over a
single number field with a chosen real embedding. Here a unit of
the field simply means a nonzero element. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Hyperreal ArchimedeanClass
variable {ι J K : Type}

def embed [Field K] (f : K →+* ℝ) : K →+* ℝ* := coeRingHom.toRingHom.comp f

theorem field [Fintype ι] {a : Space ι} (ha : AlgV a) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : K →+* ℝ) (b : ι → Kˣ),
      ∀ i, embed f (b i) = a i := by
  classical
  let S := Set.range fun i => stdPart (a i)
  let K := IntermediateField.adjoin ℚ S
  have hS : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro _ ⟨i,rfl⟩
    apply IsAlgebraic.isIntegral
    apply Galois.pull_alg Galois.realH
    rw [show Galois.realH (stdPart (a i)) = a i from (ha i).std]
    exact (ha i).algebraic
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  let : NumberField K := NumberField.of_module_finite ℚ K
  let v := fun i => (⟨stdPart (a i),IntermediateField.subset_adjoin ℚ S
    (Set.mem_range_self i)⟩ : K)
  let f : K →+* ℝ := K.val.toRingHom
  have he (i) : embed f (v i) = a i := (ha i).std
  have hv (i) : v i ≠ 0 := fun h => hn i (by rw [← he,h,map_zero])
  exact ⟨K,inferInstance,inferInstance,f,fun i => Units.mk0 _ (hv i),he⟩

variable [Fintype J] {M : Op J} {r : PowerRow J}

theorem exp_alg (hl : LogEntries M) (r : PowerRow J) (i) {v : Space J} (hv : ZedV v) :
    Alg (exponential (r.l i (M v))) := by
  rw [← character_exp (r.int i)]
  exact alg_character (r.int i) (hl.alg hv)

theorem exp_table (r : PowerRow J) (M : Op J) (z : J → ℤ) (i) :
    exponential (r.l i (M (zvec z))) = ∏ j, exponential (r.l i (M (unitV j))) ^ z j := by
  rw [← unitV_sum (zvec z),map_sum,map_sum,exponential_sum]
  exact Finset.prod_congr rfl fun j _ => by
    rw [map_smul,map_smul,smul_eq_mul,mul_comm,← exponential_int];rfl

structure Represents [Field K] (r : PowerRow J) (M : Op J) (t : Table K r.I J)
    (f : K →+* ℝ) : Prop where
  term : ∀ z i, embed f (t.vec z i) = r.term (M (zvec z)) i

theorem representation (hl : LogEntries M) (ha : ∀ i, r.a i ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : K →+* ℝ) (t : Table K r.I J),
      Represents r M t f := by
  let v : Space (r.I ⊕ (J × r.I)) := Sum.elim r.a fun ji =>
    exponential (r.l ji.2 (M (unitV ji.1)))
  have hv : AlgV v := by
    rintro (i|⟨j,i⟩)
    · exact r.alg i
    · exact exp_alg hl r i (unitV_zed j)
  have hn : ∀ i, v i ≠ 0 := by
    rintro (i|⟨j,i⟩)
    · exact ha i
    · exact (exponential_pos _).ne'
  obtain ⟨K,hK,hN,f,b,hb⟩ := field hv hn
  let t : Table K r.I J := ⟨fun i => b (Sum.inl i),fun j i => b (Sum.inr (j,i))⟩
  refine ⟨K,hK,hN,f,t,⟨fun z i => ?_⟩⟩
  rw [Table.eval,map_mul,map_prod,PowerRow.term,exp_table]
  exact congrArg₂ (· * ·) (hb (Sum.inl i)) (Finset.prod_congr rfl fun j _ => by
    rw [map_zpow₀]
    exact congrArg (fun a : ℝ* => a ^ z j) (hb (Sum.inr (j,i))))

#print axioms representation
end CubicMin.UnitEstimate
