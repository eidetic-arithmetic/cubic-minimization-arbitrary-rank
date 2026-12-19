import CubicEmbedded
import CubicFlatField

/-! The smallest rational subspace containing a vector. The same
construction on entries is used for a logarithm matrix. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x y z : Space ι} {T : MapV ι κ}

def hull (x : Space ι) : Submodule ℝ* (Space ι) where
  carrier := {y | ∀ ⦃l : Form ι⦄, RatL l → l x = 0 → l y = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro v w hv hw l hl he
    rw [map_add,hv hl he,hw hl he,add_zero]
  smul_mem' := by
    intro a v hv l hl he
    rw [map_smul,hv hl he,smul_zero]

theorem in_hull : y ∈ hull x ↔ ∀ ⦃l : Form ι⦄, RatL l → l x = 0 → l y = 0 := Iff.rfl

theorem hull_self (x : Space ι) : x ∈ hull x := in_hull.mpr fun _ _ h => h

theorem hull_le (hy : y ∈ hull x) : hull y ≤ hull x :=
  fun _ hz => in_hull.mpr fun _ h he => in_hull.mp hz h (in_hull.mp hy h he)

theorem hull_delta (x : Space ι) (δ : Delta) : δ.vec x ∈ hull x :=
  in_hull.mpr fun l hl he => by rw [← δ.form hl,he,map_zero]

theorem hull_map (hT : RatMap T) (hy : y ∈ hull x) : T y ∈ hull (T x) :=
  in_hull.mpr fun l hl he => in_hull.mp hy (l := l.comp T)
    (fun i => hl.eval (hT (unitV_zed i).rat)) he

theorem hull_relation {a : κ → ι} {b : κ → ℚ} {j : ι} (hy : y ∈ hull x)
    (h : ∑ i, b i • x (a i) = x j) : ∑ i, b i • y (a i) = y j := by
  let l : Form ι := ∑ i, (b i : ℝ*) • coord (a i) - coord j
  have eq (v) : l v = (∑ i, b i • v (a i)) - v j := by
    simp only [l,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,coord_apply,Rat.smul_def]
  have rat (i) : RatVal (l (unitV i)) := by
    rw [eq]
    exact (RatVal.sum fun k _ => by
      rw [Rat.smul_def]
      exact RatVal.mul ⟨b k,rfl⟩ ((unitV_zed i).rat _)).sub ((unitV_zed i).rat j)
  exact sub_eq_zero.mp ((eq y).symm.trans (in_hull.mp hy rat ((eq x).trans (sub_eq_zero.mpr h))))

#print axioms hull_relation
end CubicMin
