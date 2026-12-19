import CubicFrameReduction

/-! Rational coordinates of a dual row. Selecting a basis for the
rational span of its entries gives a quotient in which both the
primal and the dual vector are generic. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : Space ι} {y : Form ι}

def entries (y : Form ι) : Space ι := fun j => y (unitV j)

theorem pairing (y : Form ι) (v : Space ι) : dot v (entries y) = y v :=
  (dot_apply _ _).trans (Form.expand y v).symm

theorem dot_unit (v : Space ι) (i : ι) : dot v (unitV i) = v i := by
  classical
  simp [dot_apply,unitV_eq]

theorem generic_of_independent (hi : LinearIndependent ℚ x) : Generic x := by
  intro l hl he v
  choose a ha using hl
  have hh : ∑ i, a i • x i = 0 := by
    rw [Form.expand] at he
    simpa only [Rat.smul_def,ha,mul_comm] using he
  rw [Form.expand]
  simp [ha,Fintype.linearIndependent_iff.mp hi a hh]

theorem independent_action (hi : LinearIndependent ℚ (entries y)) {v : Space ι}
    (hv : RatV v) (hz : y v = 0) : v = 0 := by
  have h := generic_of_independent hi (l := dot v) (fun j => (dot_unit v j).symm ▸ hv j)
    ((pairing y v).trans hz)
  exact funext fun j => (dot_unit v j).symm.trans (h (unitV j))

structure Coordinates (y : Form ι) (Q : MapV ι κ) (E : MapV κ ι) : Prop where
  proj : RatMap Q
  lift : ZMap E
  dual : LinearIndependent ℚ (entries (y.comp E))
  factor : ∀ v, y (E (Q v)) = y v

theorem coordinates (y : Form ι) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : MapV ι κ) (E : MapV κ ι), Coordinates y Q E := by
  obtain ⟨κ,w,hw,hs,hi⟩ := exists_linearIndependent' ℚ (entries y)
  let : Fintype κ := Fintype.ofInjective w hw
  have hv (j) : entries y j ∈ Submodule.span ℚ (Set.range (entries y ∘ w)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose b hb using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hv j)
  let Q := emit (fun j i => (b j i : ℝ*))
  let E := emit (fun i => unitV (w i))
  have he : entries (y.comp E) = entries y ∘ w := by
    funext i
    simp [entries,E]
  refine ⟨κ,_,Q,E,?_,zmap_emit (fun i => unitV_zed _),he.symm ▸ hi,?_⟩
  · intro v hv' i
    unfold Q
    rw [emit_apply,Finset.sum_apply]
    exact RatVal.sum fun j _ => (hv' j).mul ⟨b j i,rfl⟩
  · have h (j) : y (E (Q (unitV j))) = y (unitV j) := by
      unfold Q
      rw [emit_unit]
      simpa only [E,emit_apply,map_sum,map_smul,smul_eq_mul,entries,Function.comp_apply,
        Rat.smul_def] using hb j
    intro v
    rw [← unitV_sum v,map_sum,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,map_smul,map_smul,h]

namespace Coordinates
variable {Q : MapV ι κ} {E : MapV κ ι}

omit [Fintype ι] in
theorem right (h : Coordinates y Q E) (z : Space κ) : Q (E z) = z := by
  have he (i) : Q (E (unitV i)) = unitV i := by
    apply sub_eq_zero.mp
    refine independent_action h.dual ((h.proj (h.lift (unitV_zed i)).rat).sub
      (unitV_zed i).rat) ?_
    rw [LinearMap.comp_apply,map_sub,map_sub,h.factor,sub_self]
  rw [← unitV_sum z,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he]

theorem generic (h : Coordinates y Q E) (hg : Generic x) : Generic (Q x) := by
  intro l hl he z
  have hh := hg (l := l.comp Q) (fun i => hl.eval (h.proj (unitV_zed i).rat)) he (E z)
  rwa [LinearMap.comp_apply,h.right] at hh

theorem integers (h : Coordinates y Q E) (hz : HIntV (entries y)) :
    HIntV (entries (y.comp E)) := by
  intro j
  rw [entries,LinearMap.comp_apply,Form.expand]
  exact HInt.sum fun i _ => ((h.lift (unitV_zed j)) i).hint.mul (hz i)

end Coordinates
#print axioms coordinates
end CubicMin.Pivot
