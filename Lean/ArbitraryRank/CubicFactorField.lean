import CubicCentroid
import CubicFlatField
import CubicEmbedded

/-! Idempotents of the marked centroid are algebraic. Differentiate
the two centroid equations coefficientwise. The derivative commutes
with the idempotent and differentiating its square forces zero. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} [Fintype ι] {x : Space ι} {M : MapV ι κ} {P : Op ι} {f : Marked ι}

namespace Delta
variable (δ : Delta)

def operator (M : MapV ι κ) : MapV ι κ := lin (δ.vec (mat M))

theorem op_unit (M : MapV ι κ) (i : ι) :
    δ.operator M (unitV i) = δ.vec (M (unitV i)) := by
  funext j
  rw [operator,lin_unit]
  rfl

theorem op_apply (M : MapV ι κ) (x : Space ι) :
    δ.vec (M x) = δ.operator M x + M (δ.vec x) := by
  funext i
  change δ.val (M x i) = _
  rw [Elim.expand,map_sum,Pi.add_apply,operator,lin_apply,Elim.expand,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => δ.product _ _

end Delta

theorem Marked.move_units
    (h : ∀ i j k, f.B (P (unitV i)) (unitV j) (unitV k) =
      f.B (unitV i) (P (unitV j)) (unitV k)) (x y z : Space ι) :
    f.B (P x) y z = f.B x (P y) z := by
  have he : triPull f.B P LinearMap.id LinearMap.id =
      triPull f.B LinearMap.id P LinearMap.id := Trilin.ext_units h
  exact congrArg (fun B : Trilin ι => B x y z) he

theorem Marked.Centroid.diff (h : f.Centroid P) (hf : f.Rational) (δ : Delta) :
    f.Centroid (δ.operator P) := by
  constructor
  · intro x
    rw [← unitV_sum x,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,δ.op_unit,← δ.form hf.1,h.time,map_zero,smul_zero]
  · apply Marked.move_units
    intro i j k
    have hl : RatL ((f.B.flip (unitV j)).flip (unitV k)) := fun i => hf.2 i j k
    have hr : RatL ((f.B (unitV i)).flip (unitV k)) := fun j => hf.2 i j k
    have hh := congrArg δ.val (h.move (unitV i) (unitV j) (unitV k))
    rw [δ.op_unit,δ.op_unit]
    exact (δ.form hl (P (unitV i))).symm.trans (hh.trans (δ.form hr (P (unitV j))))

theorem Marked.Factor.alg (h : f.Factor P) (hf : f.Rational) (hr : f.Faithful) :
    AlgMap P := by
  have hz (δ : Delta) (i : ι) : δ.vec (P (unitV i)) = 0 := by
    let x := unitV i
    let y := δ.operator P x
    have hh := δ.op_apply P (P x)
    rw [h.idem,← h.commute (h.diff hf δ) hr x] at hh
    have he : δ.vec (P x) = y := (δ.op_unit P i).symm
    rw [he] at hh
    change y = P y + P y at hh
    have he' := congrArg P hh
    simp only [map_add,h.idem] at he'
    have hy : P y = 0 := add_left_cancel (he'.symm.trans (add_zero _).symm)
    rw [hy,add_zero] at hh
    exact he.trans hh
  have ha (i) : AlgV (P (unitV i)) := Delta.algV fun δ => hz δ i
  intro x hx j
  rw [Elim.expand]
  exact Alg.sum fun i _ => (hx i).mul (ha i j)

#print axioms Marked.Factor.alg
end CubicMin
