import Squares.Coefficients
import Squares.LatticeCases

/-!
Remove the factor two and the internal sheet representation. The same
integer polynomial paths live in the original independent variables.
-/
noncomputable section
namespace Squares.One.Cubic
open Polynomial Filter Set Squares.One.Lattice

variable {I : Type}

def domain (I : Type) (R : Sheet.Region) : Set (Var I → ℤ) :=
  {z | (z .x,z .t) ∈ R}

def value (f : MvPolynomial (Var I) ℤ) (z : Var I → ℤ) := MvPolynomial.eval z f

theorem eval_join (p q : ℤ[X]) (v : I → ℤ[X]) (n : ℤ) :
    evalVec n (join p q v) = join (eval n p) (eval n q) (evalVec n v) := by
  funext i
  cases i <;> rfl

def unpack (z : Var I → ℤ) := ((z .x,z .t),fun i => z (.free i))

def pack (b : (ℤ × ℤ) × (I → ℤ)) := join b.1.1 b.1.2 b.2

theorem pack_unpack (z : Var I → ℤ) : pack (unpack z) = z := by
  funext i
  cases i <;> rfl

theorem unpack_pack (b : (ℤ × ℤ) × (I → ℤ)) : unpack (pack b) = b := rfl

theorem domain_nonempty {R : Sheet.Region} (h : R.Nonempty) : (domain I R).Nonempty := by
  obtain ⟨⟨x,t⟩,hb⟩ := h
  exact ⟨join x t 0,hb⟩

variable [Fintype I] {f : MvPolynomial (Var I) ℤ} (h : Core (read f)) {R : Sheet.Region}

theorem Core.descent (he : (sheet h).Escapes R) : Descent (domain I R) (value f) := by
  obtain ⟨p,q,v,hv,hl⟩ := he
  refine ⟨join p q v,fun n hn => ?_,fun m => ?_⟩
  · rw [eval_join]
    exact hv n hn
  filter_upwards [hl (2*m)] with n hn
  rw [eval_join]
  exact (mul_lt_mul_iff_right₀ (show (0 : ℤ) < 2 by decide)).mp hn

theorem Core.flat (hf : (sheet h).Flat R) : Flat (domain I R) (value f) := by
  obtain ⟨p,q,v,m,hi,hv⟩ := hf
  let z := join p q v
  refine ⟨z,value f (evalVec 0 z),?_,?_⟩
  · intro a b he
    unfold z at he
    simp only [eval_join] at he
    exact hi (congrArg unpack he)
  intro n hn
  unfold z
  rw [eval_join,eval_join]
  exact ⟨(hv n hn).1,mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    ((hv n hn).2.trans (hv 0 le_rfl).2.symm)⟩

theorem Core.transfer (hr : (sheet h).Regular R) : Resolved (domain I R) (value f) := by
  have cost (z : Var I → ℤ) :
      (sheet h).val (unpack z).1 (unpack z).2 = 2*value f z := by
    change 2*value f (pack (unpack z)) = _
    rw [pack_unpack]
  constructor
  · intro he
    obtain ⟨m,hm⟩ := hr.lower (fun e => he (h.descent e))
    refine ⟨m/2,fun z hz => ?_⟩
    have hh := hm (unpack z).1 hz (unpack z).2
    rw [cost] at hh
    omega
  intro he hf m
  have hi := hr.finite (fun e => he (h.descent e)) (fun k => hf (h.flat k)) (2*m)
  apply (hi.image pack).subset
  intro z hz
  refine ⟨unpack z,⟨hz.1,?_⟩,pack_unpack _⟩
  rw [cost]
  exact mul_le_mul_of_nonneg_left hz.2 (by decide)

end Squares.One.Cubic
