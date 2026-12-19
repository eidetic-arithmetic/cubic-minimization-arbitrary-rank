import CubicShort

/-! Finite conical combinations. A minimal positive representation
admits algebraic dual forms, even for a non-simplicial cone. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {P : Space ι → Prop} {x y : Space ι}

structure Decomposition (P : Space ι → Prop) (x : Space ι) where
  Ind : Type
  finite : Fintype Ind
  ray : Ind → Space ι
  t : Space Ind
  good : ∀ i, P (ray i)
  pos : ∀ i, 0 < t i
  eq : @emit ι Ind finite ray t = x

attribute [instance] Decomposition.finite

def Conic (P : Space ι → Prop) (x : Space ι) : Prop := Nonempty (Decomposition P x)

theorem Conic.zero : Conic P 0 := by
  refine ⟨Empty,inferInstance,fun i => i.elim,0,fun i => i.elim,fun i => i.elim,?_⟩
  rw [emit_apply];simp

theorem Conic.add_ray {a : ℝ*} (hy : Conic P y) (hp : P x) (ha : 0 < a) :
    Conic P (a • x + y) := by
  obtain ⟨d⟩ := hy
  let v : Option d.Ind → Space ι := fun i => i.elim x d.ray
  let t : Space (Option d.Ind) := fun i => i.elim a d.t
  refine ⟨_,inferInstance,v,t,?_,?_,?_⟩
  · rintro (_|i)
    · exact hp
    · exact d.good i
  · rintro (_|i)
    · exact ha
    · exact d.pos i
  · rw [emit_apply,Fintype.sum_option]
    exact congrArg (a • x + ·) ((emit_apply d.ray d.t).symm.trans d.eq)

variable [Fintype σ]

theorem subtract_positive {r t : Space σ} (ht : ∀ i, 0 ≤ t i) (hr : ∃ i, 0 < r i) :
    ∃ (a : ℝ*) (i : σ), 0 ≤ a ∧ 0 < r i ∧ t i = a * r i ∧ ∀ j, a * r j ≤ t j := by
  obtain ⟨i,hi⟩ := hr
  let s := Finset.univ.filter fun i => 0 < r i
  obtain ⟨j,hj,hm⟩ := s.exists_min_image (fun j => t j / r j)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  have hp := (Finset.mem_filter.mp hj).2
  have hn := div_nonneg (ht j) hp.le
  refine ⟨_,j,hn,hp,(div_mul_cancel₀ _ hp.ne').symm,fun k => ?_⟩
  rcases le_or_gt (r k) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hn h).trans (ht k)
  exact (le_div_iff₀ h).mp (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem Decomposition.drop {u : σ → Space ι} {a : Space σ} (hu : ∀ i, P (u i))
    (ha : ∀ i, 0 ≤ a i) (hx : emit u a = x) (hz : ∃ i, a i = 0) :
    ∃ d : Decomposition P x, Fintype.card d.Ind < Fintype.card σ := by
  have he : (∑ i ∈ support a, a i • u i) = x := by
    rw [← hx,emit_apply]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [mem_support,not_not] at hi
    rw [hi,zero_smul]
  rw [Finset.sum_subtype (support a) (p := (· ∈ support a)) (fun _ => Iff.rfl)] at he
  refine ⟨⟨↥(support a),inferInstance,fun i => u i, fun i => a i,fun i => hu i,
    fun i => lt_of_le_of_ne (ha _) (mem_support.mp i.property).symm,(emit_apply ..).trans he⟩,?_⟩
  change Fintype.card ↥(support a) < _
  rw [Fintype.card_coe]
  obtain ⟨i,hi⟩ := hz
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
    ⟨i, Finset.mem_univ _,by simp [hi]⟩)

omit [Fintype σ] in
theorem Conic.independent (h : Conic P x) :
    ∃ d : Decomposition P x, Function.Injective (emit d.ray) := by
  classical
  have hn : ∃ n : ℕ, ∃ d : Decomposition P x, Fintype.card d.Ind = n := by
    obtain ⟨d⟩ := h
    exact ⟨_,d,rfl⟩
  obtain ⟨d,hd⟩ := Nat.find_spec hn
  have h0 (r : Space d.Ind) (he : emit d.ray r = 0) : ¬∃ i, 0 < r i := by
    intro hr
    obtain ⟨a,i,-,-,hi,ha⟩ := subtract_positive (fun j => (d.pos j).le) hr
    have hh : emit d.ray (d.t - a • r) = x := by rw [map_sub,map_smul,d.eq,he,smul_zero,sub_zero]
    obtain ⟨b,hb⟩ := Decomposition.drop d.good (fun j => sub_nonneg.mpr (ha j)) hh
      ⟨i,sub_eq_zero.mpr hi⟩
    exact not_lt_of_ge (Nat.find_min' hn ⟨b,rfl⟩) (hb.trans_eq hd)
  refine ⟨d,(injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  funext i
  rcases lt_trichotomy 0 (a i) with h|h|h
  · exact (h0 a ha ⟨i,h⟩).elim
  · exact h.symm
  · exact (h0 (-a) (by rw [map_neg,ha,neg_zero]) ⟨i,neg_pos.mpr h⟩).elim

theorem alg_emit {u : σ → Space ι} (hu : ∀ i, AlgV (u i)) : AlgMap (emit u) := by
  intro x hx
  rw [emit_apply]
  exact AlgV.sum fun i _ => (hu i).smul (hx i)

omit [Fintype σ] in
theorem Conic.duals [Fintype ι] (h : Conic P x) (hp : ∀ ⦃u⦄, P u → AlgV u) :
    ∃ d : Decomposition P x, Nonempty (Duals d.ray) := by
  obtain ⟨d,hd⟩ := h.independent
  have hr := fun i => hp (d.good i)
  obtain ⟨Q,hQ,hq⟩ := (alg_emit hr).section_exists
  refine ⟨d,⟨hr,Q,hQ,fun i => ?_⟩⟩
  simpa only [emit_unit] using hd (hq (unitV i))

#print axioms Conic.duals
end CubicMin
