import CubicPowerOrder
import CubicPowerLift

/-! Take an unbounded family of least representatives. Its first
direction is orthogonal to every ignored exponent. Thus its image
under the logarithm matrix still escapes the ignored subspace. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {x y a v : Space ι} {r b : ℝ*}

theorem Minimal.flat (h : Minimal d x) (hy : y ∈ d.U) (hz : ZedV y) : Lim (dot y x) := by
  have hn : ZedV (-y) := fun i => (hz i).neg
  exact bounded_dot hz (h y hy hz) (by rw [sub_eq_add_neg];exact h _ (d.U.neg_mem hy) hn)

theorem Minimal.orthogonal (h : Minimal d x) (ht : Huge r) (ha : NearV (r⁻¹ • x) a) :
    d.U ≤ LinearMap.ker (dot a) := by
  apply d.small.induction
  intro u hu hr
  obtain ⟨c,hc,-,hz⟩ := hr.clear
  have hh := (dot_integral hz).rat.std.eval ha
  rw [map_smul,smul_eq_mul] at hh
  have he := hh.eq (Near.zero_mul ht.inv (h.flat (d.U.smul_mem c hu) hz))
  have hsym : dot (c • u) a = dot a (c • u) := by
    rw [dot_apply,dot_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsym,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hc.ne'

theorem Minimal.visible (h : Minimal d x) (ht : Huge r) (ha : NearV (r⁻¹ • x) a)
    (hn : a ≠ 0) : a ∉ d.U := by
  intro hu
  have he := LinearMap.mem_ker.mp (h.orthogonal ht ha hu)
  rw [dot_self] at he
  exact (measure_pos hn).ne' he

variable (s : PowerSystem ι)

theorem OrderAt.gap {s : PowerSystem ι} {z : Space ι}
    (ho : s.OrderAt v a) (hr : 0 < r) (ha : NearV (r⁻¹ • z) a) (hb : Tiny (r⁻¹ * b)) :
    s.Gap v z b := by
  intro j i k he
  have h₁ := ((s.row j).int i).rat.std.eval ha
  have h₂ := ((s.row j).int k).rat.std.eval ha
  have hh := h₂.lt (h₁.sub hb) (by rw [sub_zero];exact ho j k i he)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub] at hh
  exact (lt_of_mul_lt_mul_left hh (inv_pos.mpr hr).le).le

theorem direction_limit (hm : LogEnvelope M) (hs : StdMap M) {N : Op ι} (hh : NearV (mat N) (mat M)) (hv : x ∈ d.V)
    (hp : Minimal d x) (hn : ¬LimV x) (hb : Tiny b) :
    ∃ v, ZedV v ∧ d.Direction v ∧ s.Gap v (N x) (b * gauge x) := by
  obtain ⟨t,ht⟩ := above_exists x
  obtain ⟨r,a,ha⟩ := pivot_exists ht hn
  have hne : a ≠ 0 := by
    intro he
    have hh := ha.smaller
    simp [he] at hh
  have hv' := d.big.shadow (d.V.smul_mem _ hv) ha.direction
  have ho : M a ∉ d.U := fun hu => hp.visible ha.large ha.direction hne (d.ignore.back hm.inj hu)
  obtain ⟨v,hz,hd,he⟩ := s.order_direction (hs ha.direction.std) (d.move hv') ho
  have hma := near_mat hh ha.direction
  rw [map_smul] at hma
  refine ⟨v,hz,hd,he.gap ha.large.pos hma ?_⟩
  rw [mul_left_comm]
  exact Near.zero_mul hb (LimV.gauge ha.large ha.direction.lim)

#print axioms direction_limit
end CubicMin.PowerSystem
