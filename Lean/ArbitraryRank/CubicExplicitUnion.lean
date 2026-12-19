import CubicExplicitPlaces

/-! A finite family shares a set of finite places with cost at most twice the sum of its heights. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Fintype (card)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]


omit [Fintype ι] in
theorem price_bi (s : Finset ι) (f : ι → Finset (FinitePlace K)) :
    price (s.biUnion f) ≤ ∑ i ∈ s, price (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [price]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    exact (price_union _ _).trans (add_le_add le_rfl ih)

theorem shared (x : ι → K) (hn : ∀ i, x i ≠ 0) :
    ∃ S, (∀ i, UnitAt S (x i)) ∧ price S ≤ 2 * ∑ i, logHeight₁ (x i) := by
  choose f hf hp using fun i => unit_price (hn i)
  refine ⟨Finset.univ.biUnion f,fun i v hv => hf i v fun he =>
    hv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩), (price_bi _ f).trans ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hp i

theorem shared_limit (x : ι → K) (hn : ∀ i, x i ≠ 0) {b c : ℕ}
    (hc : card ι ≤ b) (hh : ∀ i, logHeight₁ (x i) ≤ c) :
    ∃ S, (∀ i, UnitAt S (x i)) ∧ price S ≤ (2:ℝ) * b * c := by
  obtain ⟨S,hu,hp⟩ := shared x hn
  refine ⟨S,hu,hp.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _))

variable {S T : Finset (FinitePlace K)} {x y : K}

theorem UnitAt.enlarge (h : UnitAt S x) (hst : S ⊆ T) : UnitAt T x :=
  fun v hv => h v (fun e => hv (hst e))

theorem UnitAt.mul (hx : UnitAt T x) (hy : UnitAt T y) : UnitAt T (x*y) :=
  fun v hv => by rw [map_mul,hx v hv,hy v hv,mul_one]

theorem UnitAt.power (hx : UnitAt T x) (n : ℤ) : UnitAt T (x^n) :=
  fun v hv => by rw [map_zpow₀,hx v hv,one_zpow]

theorem unit_prod (x : ι → K) (hu : ∀ i, UnitAt T (x i)) : UnitAt T (∏ i, x i) :=
  fun v hv => by rw [map_prod];exact Finset.prod_eq_one fun i _ => hu i v hv

#print axioms shared_limit
end CubicMin.Explicit
