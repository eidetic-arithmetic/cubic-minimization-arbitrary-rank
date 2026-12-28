import Squares.Extract
import Squares.RationalHeight

/-! Compute the integral ceiling on each residue by evaluation. The
offset is read at that residue once. It also decides graph feasibility. -/

namespace Squares.One.Search.Curve
open Polynomial
variable (s : Curve) (a D : ℤ)

def offset := (-s a) % D

def shifted := s.subst (k a + k D*var) + k (s.offset a D)

theorem divisible : ∃ q : ℤ[X], ∀ x, D*eval x q = s.shifted a D x := by
  let δ := s.offset a D
  have e : D*(-((-s a)/D)) = eval a (s.poly+C δ) := by
    simp only [eval_add,eval_poly,eval_C,δ,offset]
    linarith only [Int.emod_add_mul_ediv (-s a) D]
  obtain ⟨q,hq⟩ := clear_den 1 e
  exact ⟨q,fun x => by simpa only [shifted,one_mul,eval_add,eval_C,eval_poly,δ,
    plus_run,k_run,prod_run,var_run,subst_run] using hq x⟩

def ceiling (hD : 0 < D) : Curve where
  run x := s.shifted a D x / D
  deg := (s.shifted a D).deg
  ok := by
    obtain ⟨q,hq⟩ := s.divisible a D
    have eq : C D*q = (s.shifted a D).poly := poly_ext fun x => by
      rw [eval_mul,eval_C,hq,eval_poly]
    have deg := (Classical.choose_spec (s.shifted a D).ok).1
    change (s.shifted a D).poly.natDegree ≤ _ at deg
    rw [← eq,natDegree_C_mul hD.ne'] at deg
    exact ⟨q,deg,fun x => by simp only [← hq,Int.mul_ediv_cancel_left _ hD.ne']⟩

variable {D} (hD : 0 < D)
include hD

theorem rounded : Rounded s.poly (s.ceiling a D hD).poly D a (s.offset a D) := by
  refine ⟨hD,Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD,fun x => ?_⟩
  obtain ⟨q,hq⟩ := s.divisible a D
  rw [eval_poly,eval_poly]
  change D * (s.shifted a D x / D) = _
  rw [← hq,Int.mul_ediv_cancel_left _ hD.ne',hq]
  rfl

end Squares.One.Search.Curve
