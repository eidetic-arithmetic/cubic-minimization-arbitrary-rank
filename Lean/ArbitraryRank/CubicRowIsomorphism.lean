import CubicMinimalRows
import CubicDualCoordinates

/-! Identify the rational quotient of the short dual row with the
space of terms. This produces an algebraic change of coordinates on
the primal quotient and the inverse transpose on the dual quotient. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {x : Space ι}
  {y : Form ι} {Q : MapV ι κ} {E : MapV κ ι} {l : τ → Form ι} {a : Space τ}

omit [Fintype ι] in
theorem onto (hi : LinearIndependent ℝ* l) : Function.Surjective (LinearMap.pi l) := by
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  have hz : ∑ j, g (unitV j) • l j = 0 := by
    apply LinearMap.ext
    intro v
    have hh : g (LinearMap.pi l v) = 0 := hk (LinearMap.mem_range_self (LinearMap.pi l) v)
    rw [Form.expand] at hh
    rw [LinearMap.sum_apply,LinearMap.zero_apply,← hh]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have he := Fintype.linearIndependent_iff.mp hi _ hz
  exact hg (LinearMap.ext fun v => by rw [Form.expand];simp [he])

theorem dual_kernel {f : Form κ} (hg : Generic (entries f)) (hz : HIntV (entries f))
    {v : Space κ} (hv : StdV v) (he : f v = 0) : v = 0 := by
  have hs : StdL (dot v) := by
    intro z h
    rw [dot_apply]
    exact Std.sum fun i _ => (hv i).mul (h i)
  have h := independent hg hz hs ((pairing f v).trans he)
  exact funext fun i => (dot_unit v i).symm.trans (DFunLike.congr_fun h _)

theorem Reduced.primal_with (h : Reduced x y l a) (hd : Huge (gauge x)) (c : Coordinates y Q E)
    (hz : ∀ {v : Space κ}, AlgV v → (y.comp E) v = 0 → v = 0) :
    ∃ (P : MapV κ τ) (R : MapV τ κ), AlgMap P ∧ AlgMap R ∧
      (∀ z, R (P z) = z) ∧ (∀ z, P (R z) = z) ∧
      (∀ z i, P z i = l i (E z)) ∧ ∀ z i, P (Q z) i = l i z := by
  let P := (LinearMap.pi l).comp E
  have hp : AlgMap P := fun _ hv i => h.alg i (c.lift.rat.alg hv)
  have hf (z i) : P (Q z) i = l i z := by
    have he (j) : l i (E (Q (unitV j))) = l i (unitV j) := by
      have hv := (c.lift.rat (c.proj (unitV_zed j).rat)).sub (unitV_zed j).rat
      have hh := h.kernel hd hv (by rw [map_sub,c.factor,sub_self]) i
      rw [map_sub] at hh
      exact sub_eq_zero.mp hh
    change l i (E (Q z)) = _
    rw [← unitV_sum z,map_sum,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,map_smul,map_smul,he]
  obtain ⟨R,hr,he⟩ := hp.section_exists
  have right (z) : P (R z) = z := by
    obtain ⟨v,rfl⟩ := onto h.independent z
    rw [← show P (Q v) = LinearMap.pi l v from funext (hf v),he]
  refine ⟨P,R,hp,hr,?_,right,fun _ _ => rfl,hf⟩
  have left (i) : R (P (unitV i)) = unitV i := by
    apply sub_eq_zero.mp
    refine hz ((hr (hp (unitV_alg i))).sub (unitV_alg i)) ?_
    let v := R (P (unitV i)) - unitV i
    have hv : P v = 0 := by unfold v;rw [map_sub,he,sub_self]
    rw [LinearMap.comp_apply,← h.eq,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [LinearMap.smul_apply,show l j (E v) = 0 from congrFun hv j,smul_zero]
  intro z
  rw [← unitV_sum z,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,left]

theorem Reduced.primal (h : Reduced x y l a) (hd : Huge (gauge x)) (c : Coordinates y Q E)
    (hz : HIntV (entries y)) :
    ∃ (P : MapV κ τ) (R : MapV τ κ), AlgMap P ∧ AlgMap R ∧
      (∀ z, R (P z) = z) ∧ (∀ z, P (R z) = z) ∧
      (∀ z i, P z i = l i (E z)) ∧ ∀ z i, P (Q z) i = l i z :=
  h.primal_with hd c fun {_} hv => dual_kernel (generic_of_independent c.dual) (c.integers hz) hv.std

def adj (R : MapV τ κ) : MapV κ τ := LinearMap.pi fun i => dot (R (unitV i))

theorem adj_form (R : MapV τ κ) (f : Form κ) (i : τ) :
    adj R (entries f) i = f (R (unitV i)) := pairing _ _

theorem adj_identity {P : MapV κ τ} {R : MapV τ κ} (hi : ∀ z, R (P z) = z) (v : Space κ) :
    adj P (adj R v) = v := by
  have he : entries ((dot v).comp R) = adj R v := by
    funext i
    change dot v (R (unitV i)) = dot (R (unitV i)) v
    rw [dot_apply,dot_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  funext i
  rw [← he,adj_form,LinearMap.comp_apply,hi,dot_unit]

theorem Reduced.pair_with (h : Reduced x y l a) (hd : Huge (gauge x)) (c : Coordinates y Q E)
    (hz : ∀ {v : Space κ}, AlgV v → (y.comp E) v = 0 → v = 0) :
    ∃ (P D : MapV κ τ), AlgMap P ∧ AlgMap D ∧ Function.Bijective P ∧ Function.Bijective D ∧
      D (entries (y.comp E)) = a ∧ ∀ i, P (Q x) i = l i x := by
  classical
  obtain ⟨P,R,hp,hr,h₁,h₂,h₃,h₄⟩ := h.primal_with hd c hz
  have ha : AlgMap (adj R) := by
    intro v hv i
    change Alg (dot (R (unitV i)) v)
    rw [dot_apply]
    exact Alg.sum fun j _ => (hr (unitV_alg i) j).mul (hv j)
  refine ⟨P,adj R,hp,ha,⟨Function.LeftInverse.injective h₁,Function.RightInverse.surjective h₂⟩,
    ⟨Function.LeftInverse.injective (adj_identity h₁),Function.RightInverse.surjective
      (adj_identity h₂)⟩,?_,h₄ x⟩
  funext i
  rw [adj_form,LinearMap.comp_apply,← h.eq,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul,← h₃,h₂,unitV_eq,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem Reduced.pair (h : Reduced x y l a) (hd : Huge (gauge x)) (c : Coordinates y Q E)
    (hz : HIntV (entries y)) :
    ∃ (P D : MapV κ τ), AlgMap P ∧ AlgMap D ∧ Function.Bijective P ∧ Function.Bijective D ∧
      D (entries (y.comp E)) = a ∧ ∀ i, P (Q x) i = l i x :=
  h.pair_with hd c fun {_} hv => dual_kernel (generic_of_independent c.dual) (c.integers hz) hv.std

#print axioms Reduced.pair
end CubicMin.Pivot
