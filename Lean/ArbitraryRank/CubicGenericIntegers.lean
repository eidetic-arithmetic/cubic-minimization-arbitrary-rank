import CubicHorizontal
import CubicSubspaceTest

/-! Integral points avoiding an increasing list of rational
hyperplanes have a generic limit over the reals. An exact algebraic
relation would give an exact rational relation along the sequence. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Filter Module
variable {ι : Type} [Fintype ι] {x : Space ι}

theorem independent (hg : Generic x) (hz : HIntV x) {l : Form ι} (hl : StdL l)
    (he : l x = 0) : l = 0 := by
  obtain ⟨u,hu,hz'⟩ := hz.track
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, l (unitV i) ≠ 0 := by
    by_contra! hall
    exact hn (LinearMap.ext fun z => by rw [Form.expand];simp [hall])
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ hi
  have hr : RatL (extractForm φ l) := fun i =>
    ⟨_,extract_eval _ _ (unitV_zed i).rat⟩
  have ha : extractForm φ l x = 0 := by
    apply (hr.std.onTrack hu).zero.mpr
    filter_upwards [(hl.onTrack hu).zero.mp he] with n hh
    rw [extract_eval _ _ (hz' n).rat,hh,map_zero,Rat.cast_zero]
  have hh : extractForm φ l = 0 := LinearMap.ext (hg hr ha)
  have h0 := extract_eval φ l (unitV_zed i).rat
  rw [hh,LinearMap.zero_apply,hφ,Rat.cast_one] at h0
  exact zero_ne_one h0

theorem generic_test (p : Space ι → Prop)
    (h : ∀ E : Finset (Form ι), (∀ l ∈ E, RatL l ∧ l ≠ 0) →
      ∃ x, ZedV x ∧ p x ∧ ∀ l ∈ E, l x ≠ 0) :
    ∃ (x : Space ι) (u : ℕ → Space ι), Generic x ∧ HIntV x ∧
      TrackV u x ∧ (∀ n, ZedV (u n)) ∧ ∀ n, p (u n) := by
  classical
  obtain ⟨l,-,he⟩ := alg_rows (ι := ι)
  let E := fun n => ((Finset.range (n+1)).image l).filter (fun a => RatL a ∧ a ≠ 0)
  choose u hz hp hu using fun n => h (E n) (fun _ ha => (Finset.mem_filter.mp ha).2)
  obtain ⟨x,hx⟩ := of_std_trackV fun n => (hz n).std
  refine ⟨x,u,?_,fun i => ⟨_,hx i,fun n => hz n i⟩,hx,hz,hp⟩
  intro a ha hax y
  by_contra hn
  obtain ⟨m,hm⟩ := he a ha.alg
  obtain ⟨n,hn',hx'⟩ := ((eventually_nat m).and ((ha.std.onTrack hx).zero.mp hax)).exists
  exact hu n a (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le hn'),hm⟩,ha,fun h => hn (by rw [h];rfl)⟩) hx'

theorem gauge_bound (x : Space ι) (i : ι) : |x i| ≤ gauge x :=
  (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem generic_large [Nontrivial ι] (hg : Generic x) (hz : HIntV x) : Huge (gauge x) := by
  refine huge_of_nonneg (zero_le_one.trans (le_gauge x)) fun h => ?_
  have hv := hz.finite (fun i => h.of_abs_le (gauge_bound x i))
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let l : Form ι := x i • coord j - x j • coord i
  have hl : RatL l := fun k => ((hv i).mul (unitV_zed k j)).sub ((hv j).mul (unitV_zed k i)) |>.rat
  have he : l x = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have h0 := hg hl he (unitV j)
  classical
  have hi : x i = 0 := by simpa [l,unitV_eq,hij] using h0
  have hn := hg (l := coord i) (fun t => (unitV_zed t i).rat) hi (unitV i)
  simp [unitV_eq] at hn

#print axioms generic_test
end CubicMin.Pivot
