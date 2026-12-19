import CubicRationalSpace

/-! A rational space has a finite list of defining rational
equations. This supplies both membership tests and transfer. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Module Filter
variable {ι : Type} [Fintype ι] {V : Submodule ℝ* (Space ι)} {x y : Space ι}

def extractForm (φ : Dual ℚ ℝ*) (l : Form ι) : Form ι :=
  ∑ i, (φ (l (unitV i)) : ℝ*) • coord i

theorem extract_eval (φ : Dual ℚ ℝ*) (l : Form ι) (hx : RatV x) :
    extractForm φ l x = (φ (l x) : ℝ*) := by
  rw [extractForm,LinearMap.sum_apply,Form.expand,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q,hq⟩ := hx i
  rw [LinearMap.smul_apply,smul_eq_mul,coord_apply,hq,← Rat.smul_def q,map_smul,
    smul_eq_mul,Rat.cast_mul,mul_comm]

theorem RatSpace.separate (h : RatSpace V) (hx : x ∉ V) :
    ∃ l : Form ι, RatL l ∧ V ≤ LinearMap.ker l ∧ l x ≠ 0 := by
  obtain ⟨φ,hφ⟩ := not_forall.mp (mt of_extract hx)
  obtain ⟨l,hl,hv⟩ := Submodule.exists_le_ker_of_notMem hφ
  obtain ⟨ψ,hψ⟩ := Projective.exists_dual_eq_one ℚ hl
  have hr : RatL (extractForm ψ l) := fun i =>
    ⟨_,extract_eval _ _ (unitV_zed i).rat⟩
  refine ⟨_,hr,h.induction (fun y hy hyr => ?_),?_⟩
  · rw [LinearMap.mem_ker,extract_eval _ _ hyr,LinearMap.mem_ker.mp (hv hy),map_zero,Rat.cast_zero]
  · intro he
    have hh := extract_eval ψ l (extract_rat φ x)
    rw [hr.extract,he,map_zero,hψ,Rat.cast_zero,Rat.cast_one] at hh
    exact zero_ne_one hh

theorem RatSpace.contains (h : RatSpace V) (hx : x ∈ V) : CubicMin.hull x ≤ V := by
  intro y hy
  by_contra hn
  obtain ⟨l,hl,hv,he⟩ := h.separate hn
  exact he (in_hull.mp hy hl (LinearMap.mem_ker.mp (hv hx)))

theorem RatSpace.equations (h : RatSpace V) :
    ∃ s : Finset (Form ι), (∀ l ∈ s, RatL l) ∧ (∀ x, x ∈ V ↔ ∀ l ∈ s, l x = 0) := by
  let S := {l : Form ι | RatL l ∧ V ≤ LinearMap.ker l}
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ*) S).mp
    (IsNoetherian.noetherian _)
  refine ⟨s,fun _ hl => (hs hl).1,fun x => ⟨fun hx _ hl => (hs hl).2 hx,fun hx => ?_⟩⟩
  by_contra hn
  obtain ⟨l,hl,hv,hn⟩ := h.separate hn
  have hh : l ∈ Submodule.span ℝ* S := Submodule.subset_span ⟨hl,hv⟩
  rw [he] at hh
  have hsub : Submodule.span ℝ* (s : Set (Form ι)) ≤ LinearMap.ker (LinearMap.applyₗ x) :=
    Submodule.span_le.mpr fun f hf => hx f hf
  exact hn (hsub hh)

theorem RatSpace.track (h : RatSpace V) {u : ℕ → Space ι} (hu : TrackV u x) :
    x ∈ V ↔ ∀ᶠ n in along, u n ∈ V := by
  obtain ⟨s,hs,he⟩ := h.equations
  simp only [he]
  rw [eventually_all_finset]
  exact forall_congr' fun l => forall_congr' fun hl => ((hs l hl).std.onTrack hu).zero

theorem RatSpace.shadow (h : RatSpace V) (hx : x ∈ V) (he : NearV x y) : y ∈ V := by
  obtain ⟨s,hs,hh⟩ := h.equations
  exact (hh y).mpr fun l hl => (((hs l hl).std.eval he).eq
    (((hh x).mp hx l hl).symm ▸ Std.zero.near))

#print axioms RatSpace.equations
end CubicMin
