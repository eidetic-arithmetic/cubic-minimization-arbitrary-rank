import CubicRationalHull
import CubicDensity

/-! The projection induction stops when it fixes the entire rational
hull of the line. This includes rational and zero directions. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Kronecker
variable {ι : Type} [Fintype ι] {P : Op ι} {q y : Space ι} {i : ι}

theorem period_hull (hP : StdMap P) (he : P q = q) (hy : y ∈ hull q) (hi : P y i ≠ y i) :
    ∃ m x : Space ι, HIntV m ∧ m - P x ≠ 0 ∧ TinyV (m - P x) ∧
      ∀ j, Fixed P j → (m - P x) j = 0 := by
  have hh : ∃ j, ¬RatVal (P (unitV j) i) := by
    by_contra! h
    have hl : RatL ((coord i).comp P - coord i) := fun j =>
      (h j).sub ((unitV_zed j i).rat)
    exact hi (sub_eq_zero.mp (in_hull.mp hy hl (by simp [he])))
  obtain ⟨j,hj⟩ := hh
  obtain ⟨t,m,ht,hz,hm,ha⟩ := recurrence (P (unitV j))
  refine ⟨m,t • unitV j,hm,?_,by rw [map_smul]; exact ha,?_⟩
  · intro h0
    rw [map_smul,sub_eq_zero] at h0
    have hr : m i / t = P (unitV j) i := by
      rw [h0,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ht.pos.ne']
    have hs : Std (m i / t) := by rw [hr];exact hP (unitV_std _) i
    exact hj (hr ▸ (hm i).ratio_std hz hs)
  · intro k hk
    have hb := ha k
    change Tiny (m k - t * P (unitV j) k) at hb
    rw [map_smul,Pi.sub_apply,Pi.smul_apply,hk (unitV j)]
    rw [hk (unitV j)] at hb
    exact ((hm k).sub (hz.mul (unitV_zed j k).hint)).small
      (abs_lt.mpr ⟨Std.one.neg.near.lt hb (by norm_num),hb.lt Std.one.near zero_lt_one⟩)

theorem raise_hull (hP : StdMap P) (hy : y ∈ hull q) (hi : P y ≠ y) :
    ∃ j, ∃ v : Space ι, StdV v ∧ Approximates P q v ∧
      (missing (extend P j v)).card < (missing P).card := by
  by_cases h : P q = q
  · obtain ⟨i,hh⟩ := Function.ne_iff.mp hi
    obtain ⟨m,u,hm,hn,hw,hz⟩ := period_hull hP h hy hh
    obtain ⟨j,v,hj,hv,he,hj'⟩ := normalize_nonzero hn
    exact ⟨j,v,hv.std,from_period hm hw hv,smaller (fun hf => hj (hz j hf)) he
      (fun k hk => hj' k (hz k hk))⟩
  · obtain ⟨j,v,hj,hv,he,hj'⟩ := normalize_nonzero (sub_ne_zero.mpr (Ne.symm h))
    have hz (k) (hk : Fixed P k) : (q - P q) k = 0 := sub_eq_zero.mpr (hk q).symm
    exact ⟨j,v,hv.std,from_line hv,smaller (fun hf => hj (hz j hf)) he
      (fun k hk => hj' k (hz k hk))⟩

#print axioms raise_hull
end CubicMin.Kronecker
