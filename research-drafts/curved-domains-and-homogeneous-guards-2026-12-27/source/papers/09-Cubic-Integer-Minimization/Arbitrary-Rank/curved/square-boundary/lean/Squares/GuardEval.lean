import Squares.Prices

/-!
Read a rational convex constraint at the coordinate basis. Multiplication
by a common positive denominator preserves both comparison relations.
-/

namespace Squares.One.Search
open Set
variable {I : Type} [Fintype I] [DecidableEq I]

def unitQ (i : I) := (Pi.single i 1 : I → ℚ)
def unitZ (i : I) := (Pi.single i 1 : I → ℤ)

theorem expandQ (v : I → ℚ) : ∑ i, (v i) • unitQ i = v := by
  simp only [unitQ,← Pi.single_smul]
  simpa using Finset.univ_sum_single v

theorem expandZ (v : I → ℤ) : ∑ i, (v i) • unitZ i = v := by
  simp only [unitZ,← Pi.single_smul]
  simpa using Finset.univ_sum_single v

omit [Fintype I] in
theorem unit_cast (i : I) : castGrid (unitZ i) = unitQ i := by
  ext j
  by_cases e : j=i <;> simp [castGrid,unitZ,unitQ,e]

theorem linear_read (L : Price (I → ℚ)) (v : I → ℚ) :
    L v = ∑ i, L (unitQ i) * v i := by
  conv_lhs => rw [← expandQ v,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem bilinear_read (A : Form (I → ℚ)) (u v : I → ℚ) :
    A u v = ∑ i, ∑ j, A (unitQ i) (unitQ j)*(u i*v j) := by
  conv_lhs => rw [← expandQ u,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,linear_read _ v,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

abbrev Tokens (I : Type) := Option (I ⊕ I × I)

def factorCost : Tokens I → Cost I
  | none => Cost.const 1
  | some (.inl i) => Cost.monom 1 [i] (by simp)
  | some (.inr (i,j)) => Cost.monom 1 [i,j] (by simp)

def priceAt (Q : Guard I) : Tokens I → ℚ
  | none => Q.c
  | some (.inl i) => Q.b (unitQ i)
  | some (.inr (i,j)) => Q.A (unitQ i) (unitQ j)

def compileGuard (Q : Guard I) : PriceList I := PriceList.linear (priceAt Q) factorCost

theorem compiled (Q : Guard I) (v : I → ℤ) :
    (compileGuard Q).val v = Q.val (castGrid v) := by
  rw [compileGuard,PriceList.linear_val,Guard.val,linear_read Q.b,bilinear_read Q.A]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,priceAt,factorCost,
    Cost.const_run,Cost.monom_run,List.map_nil,List.map_cons,List.prod_nil,List.prod_cons,
    one_mul,mul_one,Int.cast_mul,Int.cast_one,castGrid]
  ring

theorem compiled_num (Q : Guard I) (v : I → ℤ) :
    ((compileGuard Q).num v:ℚ) = ((compileGuard Q).den:ℚ)*Q.val (castGrid v) := by
  rw [← compiled,PriceList.val,mul_div_cancel₀ _ (by exact_mod_cast (compileGuard Q).pos.ne')]

def accepted (bd : Bool) (q : ℤ) := if bd then q = 0 else q ≤ 0

instance (bd : Bool) (q : ℤ) : Decidable (accepted bd q) := by
  unfold accepted; infer_instance

def allowed (q : Cost I) (bd : Bool) := {z | accepted bd (q z)}

theorem allowed_eq (Q : Guard I) (bd : Bool) :
    allowed (compileGuard Q).num bd = Q.region bd := by
  have hd : 0 < ((compileGuard Q).den:ℚ) := by exact_mod_cast (compileGuard Q).pos
  ext z
  cases bd
  · change (compileGuard Q).num z ≤ 0 ↔ Q.val (castGrid z) ≤ 0
    rw [← Int.cast_le (R := ℚ),Int.cast_zero,compiled_num]
    conv_rhs => rw [← mul_le_mul_iff_right₀ hd,mul_zero]
  change (compileGuard Q).num z = 0 ↔ Q.val (castGrid z) = 0
  rw [← Int.cast_inj (α := ℚ),Int.cast_zero,compiled_num,mul_eq_zero]
  simp [hd.ne']

end Squares.One.Search
