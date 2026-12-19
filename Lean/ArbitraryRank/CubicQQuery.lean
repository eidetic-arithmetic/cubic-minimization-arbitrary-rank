import CubicQCursor

/-! The uniformity statement for the Sturm–Tarski query. Degrees have a syntactic upper bound independent of the real assignment. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
variable {A B C : Zone}

namespace Series

variable {f g : A → ℝ[X]}

theorem computeIndex (h : Series A f) (k : Series A g) :
    Expr A (fun p => RealQE.index (f p) (g p)) := by
  obtain ⟨m,hm,em⟩ := h.bound
  obtain ⟨n,hn,en⟩ := k.bound
  let s : A → Cursor := fun p => ⟨0,1,f p,g p⟩
  have hs : Cursor.Ready A s := Cursor.ready.mpr ⟨Expr.zero,Expr.one,h,k⟩
  have hh := hs.run (((Reads.const 2).mul hm).add hn)
  refine (Cursor.ready.mp hh).1.congr fun p => ?_
  rw [Cursor.finish,Cursor.result]
  simp only [s,one_mul,zero_add]
  exact RealQE.approx_eq _ _ _ (Nat.add_le_add (Nat.mul_le_mul_left 2 (em p)) (en p))

theorem query (h : Series A f) (k : Series A g) :
    Expr A (fun p => ∑ x ∈ RealQE.zeros (f p), RealQE.sg ((g p).eval x)) :=
  ((h.computeIndex (h.deriv.mul k)).div Expr.two).congr fun _ => by
    rw [RealQE.tarski,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Series

#print axioms Series.computeIndex
#print axioms Series.query
end CubicMin.Machine.QE
