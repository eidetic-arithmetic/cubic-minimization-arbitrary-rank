import CubicRealInterpret
import CubicRealLevels
import CubicLaurent

/-! Each supported monomial contributes one character. In particular
terms already have nonzero coefficients and distinct exponent vectors.
This step works at arbitrary real arguments, including zeros. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open Hyperreal RCF
variable {Γ : Type} [Fintype Γ]

def degrees (m : Γ →₀ ℕ) : Γ → ℤ := fun i => (m i : ℤ)

theorem on_monomial (m : Γ →₀ ℕ) (y : Env Γ) :
    character (Level.row (degrees m)) (Level.int _) (embed y) =
      ((∏ i ∈ m.support, y i ^ (m i) : ℝ) : ℝ*) := by
  have he (i) : ((Level.int (degrees m)) i).choose = (m i : ℤ) := by
    apply Int.cast_injective (α := ℝ*)
    rw [← ((Level.int (degrees m)) i).choose_spec,Level.coeff]
    rfl
  have hp : ∏ i ∈ m.support, y i ^ (m i) = ∏ i, y i ^ (m i) := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,pow_zero]
  rw [hp,character]
  change _ = coeRingHom _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [he,zpow_natCast,map_pow]
  rfl

def rowOf (p : Poly Γ) : PowerRow Γ where
  I := ↥p.support
  a m := ↑(p.coeff m.val : ℝ)
  l m := Level.row (degrees m.val)
  alg m := alg_of_algebraic ((mem_algebraicClosure_iff.mp
    (p.coeff m.val).property).algHom Galois.realH)
  int _ := Level.int _

theorem row_full (p : Poly Γ) (h : p ≠ 0) : Nonempty (rowOf p).I := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr h
  exact ⟨⟨m,hm⟩⟩

theorem row_coeff (p : Poly Γ) (m : (rowOf p).I) : (rowOf p).a m ≠ 0 := by
  intro h
  apply MvPolynomial.mem_support_iff.mp m.property
  exact Subtype.ext (coe_eq_zero.mp h)

theorem row_distinct (p : Poly Γ) : Function.Injective (rowOf p).l := by
  intro m d h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  have he := congrArg (fun l : Form Γ => l (unitV i)) h
  change Level.row (degrees m.val) (unitV i) = Level.row (degrees d.val) (unitV i) at he
  rw [Level.coeff,Level.coeff] at he
  exact Nat.cast_injective (R := ℤ) (Int.cast_injective (α := ℝ*) he)

omit [Fintype Γ] in
theorem read_expansion (p : Poly Γ) (y : Env Γ) :
    read y p = ∑ m ∈ p.support, (p.coeff m : ℝ) * ∏ i ∈ m.support, y i ^ (m i) :=
  MvPolynomial.eval₂_eq (base.subtype : Coeff →+* ℝ) y p

theorem row_eval (p : Poly Γ) (y : Env Γ) :
    (rowOf p).laurent (embed y) = (read y p : ℝ*) := by
  rw [read_expansion,← Finset.sum_coe_sort,PowerRow.laurent]
  change _ = coeRingHom _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  exact congrArg (fun z => (rowOf p).a i * z) (on_monomial i.val y)

#print axioms row_eval
end CubicMin.RealQE
