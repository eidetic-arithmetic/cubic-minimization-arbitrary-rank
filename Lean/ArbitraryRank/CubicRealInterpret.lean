import CubicRealBind
import CubicNumbers
import CubicRealLanguage

/-! Interpret the optimizer's real formulas in the standard copy of
the reals. The resulting circuit contains only algebraic constants
and has no quantifiers. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RealQE
open RCF Hyperreal ArchimedeanClass
variable {Γ ι : Type}

def embed (y : Env Γ) : Space Γ := fun i => ↑(y i)
theorem embed_std (y : Env Γ) : StdV (embed y) := fun _ => Std.real _
theorem embed_out {y : Space Γ} (h : StdV y) :
    embed (fun i => stdPart (y i)) = y := funext h
theorem embed_sum (y : Env Γ) (z : Env ι) :
    embed (Sum.elim y z) = Sum.elim (embed y) (embed z) := by
  funext i
  cases i <;> rfl

theorem in_base {x : ℝ*} (h : Alg x) : stdPart x ∈ base := by
  apply mem_algebraicClosure_iff.mpr
  apply Galois.pull_alg Galois.realH
  rw [show Galois.realH (stdPart x) = x from h.std]
  exact h.algebraic

noncomputable def interp (y : Env Γ) : Term Γ → ℝ
  | .var i => y i
  | .lit a _ => stdPart a
  | .add a b => interp y a + interp y b
  | .sub a b => interp y a - interp y b
  | .mul a b => interp y a * interp y b
  | .div a b => interp y a / interp y b
  | .abs a => |interp y a|
  | .pow a n => interp y a ^ n
  | @Term.sum _ σ _ a => ∑ i : σ, interp y (a i)

theorem interp_eq (y : Env Γ) (t : Term Γ) : (interp y t : ℝ*) = t.eval (embed y) := by
  induction t with
  | var i => rfl
  | lit a h => exact h.std
  | add _ _ h k => rw [interp,coe_add,h,k,Term.eval]
  | sub _ _ h k => rw [interp,coe_sub,h,k,Term.eval]
  | mul _ _ h k => rw [interp,coe_mul,h,k,Term.eval]
  | div _ _ h k => rw [interp,coe_div,h,k,Term.eval]
  | abs _ h => rw [interp,coe_abs,h,Term.eval]
  | pow a n h =>
    rw [interp,Term.eval,← h]
    exact map_pow coeRingHom _ n
  | sum a h =>
    rw [interp,Term.eval,← Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)]
    exact map_sum coeRingHom _ _

def encode (t : Term Γ) : Code fun y => interp y t := by
  induction t with
  | var i => exact .var i
  | lit a h => exact .lit (stdPart a) (in_base h)
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ a b => exact a.div b
  | abs _ a => exact a.abs
  | pow _ n a => exact a.pow n
  | sum _ a => exact Code.sum Finset.univ a

def compile (p : Formula Γ) : Test fun y => p.holds (embed y) := by
  induction p with
  | eq s t =>
    exact Test.congr ((encode s).eq (encode t)) fun y => by
      rw [Formula.holds,← interp_eq,← interp_eq,coe_eq_coe]
  | lt s t =>
    exact Test.congr ((encode s).lt (encode t)) fun y => by
      rw [Formula.holds,← interp_eq,← interp_eq,coe_lt_coe]
  | le s t =>
    exact Test.congr ((encode s).le (encode t)) fun y => by
      rw [Formula.holds,← interp_eq,← interp_eq,coe_le_coe]
  | neg _ a => exact Test.neg a
  | both _ _ a b => exact Test.both a b
  | each _ a => exact Test.each a
  | univ ι _ a =>
    refine Test.congr (bind a) fun y => ?_
    rw [Formula.holds]
    constructor
    · intro h z hz
      have he := h (fun i => stdPart (z i))
      rwa [embed_sum,embed_out hz] at he
    · intro h z
      rw [embed_sum]
      exact h _ (embed_std z)

def decision : RCF.Decision where
  run p := Test.answer (compile p)
  spec p := by
    rw [Test.correct,show embed (0 : Env Empty) = 0 from funext (fun i => nomatch i)]

#print axioms compile
#print axioms decision
end CubicMin.RealQE
