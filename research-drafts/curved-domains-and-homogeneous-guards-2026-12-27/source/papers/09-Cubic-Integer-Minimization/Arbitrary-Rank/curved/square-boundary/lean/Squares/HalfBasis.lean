import Squares.HalfChart
import Squares.IdentityTest

/-! Recover the unique scalar price of a nonconstant affine constraint
from two evaluations after a change of coordinates. -/

namespace Squares.One.Search.Half
open Set Columns Squares.One.Lattice
variable {I N : Type}

def depth [DecidableEq N] (q : Cost (Option N)) := q 0 - q (unitZ none)

def normal [DecidableEq N] (q : Cost (Option N)) : Cost (Option N) :=
  Cost.const (q 0) - Cost.monom (depth q) [none] (by simp)

def Fits [DecidableEq N] (q : Cost (Option N)) :=
  0 < depth q ∧ ∀ z, q z = normal q z

theorem normal_val [DecidableEq N] (q : Cost (Option N)) (z) :
    normal q z = q 0 - depth q*z none := by simp [normal]

theorem fits [DecidableEq N] (q : Cost (Option N)) {c d : ℚ} (hd : 0 < d)
    (e : ∀ z, (q z : ℚ) = c - d*z none) : Fits q := by
  have hc : (q 0 : ℚ) = c := by simp [e]
  have h : (depth q : ℚ) = d := by simp [depth,e,unitZ]
  constructor
  · exact Int.cast_pos.mp (h.symm ▸ hd : 0 < (depth q : ℚ))
  intro z
  rw [normal_val,← Int.cast_inj (α := ℚ),Int.cast_sub,Int.cast_mul,h,hc,e]

instance [Fintype N] [DecidableEq N] (q : Cost (Option N)) : Decidable (Fits q) :=
  let _ := q.same (normal q)
  inferInstanceAs (Decidable (0 < depth q ∧ ∀ z, q z = normal q z))

variable [Fintype I]

theorem frame (L : Charge I) (nz : ∃ v, L v ≠ 0) :
    ∃ n : ℕ, ∃ M : Columns (Option (Fin n)) I, Function.Bijective (act M) ∧
      ∃ d : ℚ, 0 < d ∧ ∀ z, L (act M z) = -d*z none := by
  obtain ⟨p,_,hp,gen⟩ := generator L ⊤ (by simpa using nz)
  obtain ⟨n,B,hB,all⟩ := basis L.ker
  let tail := fun z : Option (Fin n) → ℤ => fun i => z (some i)
  let g := fun z : Option (Fin n) → ℤ => z none • p + B (tail z)
  have add (z w) : g (z+w) = g z + g w := by
    change (z none+w none) • p + B (tail z + tail w) = _
    unfold g
    rw [add_smul,map_add]
    abel
  have E (z) : L (g z) = (z none : ℚ)*L p := by
    have h : L (B (tail z)) = 0 := (all _).mpr ⟨_,rfl⟩
    rw [show g z = z none • p + B (tail z) from rfl,map_add,map_smul,h,add_zero,zsmul_eq_mul]
  obtain ⟨M,eq⟩ := of_add g add
  refine ⟨n,M,⟨?_,?_⟩,-L p,neg_pos.mpr hp,?_⟩
  · intro x y he
    rw [eq,eq] at he
    have a : x none = y none := by
      have e := congrArg L he
      rw [E,E] at e
      exact_mod_cast mul_right_cancel₀ hp.ne e
    unfold g at he
    rw [a,add_right_inj] at he
    funext i
    cases i with
    | none => exact a
    | some i => exact congrFun (hB he) i
  · intro z
    obtain ⟨k,hk⟩ := gen z (by simp)
    have ker : z-k • p ∈ L.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,zsmul_eq_mul,hk,sub_self]
    obtain ⟨v,hv⟩ := (all _).mp ker
    refine ⟨pack k v,?_⟩
    rw [eq]
    change k • p + B v = z
    rw [hv,add_sub_cancel]
  intro z
  rw [eq,E,neg_neg,mul_comm]

variable [DecidableEq I]

def Valid (q : Cost I) (n : ℕ) (M : Columns (Option (Fin n)) I) :=
  Function.Bijective (act M) ∧ Fits (q.after (route M))

theorem complete {Q : Guard I} (h : ¬Q.Static) (zero : ∀ z, Q.image z = 0) :
    ∃ n M, Valid (compileGuard Q).num n M := by
  obtain ⟨z,_,hz⟩ := Guard.integer_drift h
  obtain ⟨n,M,bij,d,hd,eq⟩ := frame (Guard.restrict Q.b) ⟨z,hz⟩
  let D : ℚ := (compileGuard Q).den
  have pos : 0 < D := by unfold D; exact_mod_cast (compileGuard Q).pos
  refine ⟨n,M,bij,fits _ (c := D*Q.c) (mul_pos pos hd) ?_⟩
  intro v
  have e : Q.A (castGrid (act M v)) = 0 := zero _
  change ((compileGuard Q).num (act M v):ℚ) = _
  rw [compiled_num,Guard.val,e,LinearMap.zero_apply,zero_add]
  change D * (Guard.restrict Q.b (act M v) + Q.c) = _
  rw [eq]
  ring

end Squares.One.Search.Half
