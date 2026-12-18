import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardProgram

/-! An exact zero/one minimum for arbitrary bounded systems with products and signed affine rows. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Program

variable {A G : Type} [Fintype A] [Fintype G] (P : Program A G)

theorem positive : P.network.positive := by
  intro z hz
  obtain ⟨hs,_,_,hg⟩ := (P.feasible_outer z).mp hz
  change 0 ≤ P.outer.val z
  rw [P.val_outer]
  exact add_nonneg (sub_nonneg.mpr hs.2) (Finset.sum_nonneg fun i _ => Gate.nonneg (hg i))

theorem sound {z : Name A G → ℤ} (hz : P.network.correct z) (hv : P.outer.val z = 0) :
    P.solves (fun a => z (.inl a)) := by
  obtain ⟨hs,hb,hr,hg⟩ := (P.feasible_outer z).mp hz.1
  obtain ⟨he,hl⟩ := (P.exact_req z).mp hz.2
  rw [P.val_outer] at hv
  have hn := fun i => Gate.nonneg (hg i)
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sub_nonneg.mpr hs.2)
    (Finset.sum_nonneg fun i _ => hn i)).mp hv
  have h : z sw = 1 := by omega
  rw [h, mul_one] at he
  rw [h] at hl
  rw [he] at hb
  refine ⟨hb,(P.enabled z h).mp hr,fun g => ?_⟩
  exact Gate.sound ⟨hb _,hb _,hb _⟩ (hg g) (hl g)
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h₂ g (Finset.mem_univ g))

theorem complete_at {x : A → ℤ} (hx : P.solves x) :
    ∃ z, P.network.correct z ∧ P.outer.val z = 0 ∧ ∀ a, z (.inl a) = x a := by
  have hb (i : G) : ((P.gate i).map x).within P.depth :=
    ⟨hx.1 _,hx.1 _,hx.1 _⟩
  choose y hg hl hv using fun i => Gate.complete (hb i) (hx.2.2 i)
  let z := join x 1 (big P.depth) y
  refine ⟨z, ⟨(P.feasible_outer z).mpr ?_, (P.exact_req z).mpr ?_⟩, ?_,fun _ => rfl⟩
  · exact ⟨⟨zero_le_one,le_rfl⟩,hx.1,(P.enabled z rfl).mpr hx.2.1,hg⟩
  · exact ⟨(mul_one _).symm,hl⟩
  · rw [P.val_outer]
    change 1 - (1:ℤ) + (∑ i, Gate.value (y i)) = 0
    rw [Finset.sum_eq_zero (fun i _ => hv i)]
    norm_num

theorem complete {x : A → ℤ} (hx : P.solves x) :
    ∃ z, P.network.correct z ∧ P.outer.val z = 0 := by
  obtain ⟨z,hz,hv,_⟩ := P.complete_at hx
  exact ⟨z,hz,hv⟩

theorem inactive : ∃ z, P.network.correct z ∧ P.outer.val z = 1 := by
  let z : Name A G → ℤ := join (fun _ => 0) 0 0 (fun _ => Gate.idle P.depth)
  have h := Gate.inactive P.depth
  refine ⟨z, ⟨(P.feasible_outer z).mpr ?_,(P.exact_req z).mpr ?_⟩,?_⟩
  · exact ⟨⟨le_rfl,zero_le_one⟩,fun _ => (abs_zero.le : |(0:ℤ)| ≤ 0),
      P.disabled z rfl (fun _ => rfl), fun _ => h.1⟩
  · exact ⟨(mul_zero _).symm,fun _ => h.2.1⟩
  · rw [P.val_outer]
    change 1 - (0:ℤ) + (∑ _ : G, Gate.value (Gate.idle P.depth)) = 1
    simp [h.2.2]

variable {n : ℕ} (e : P.Vars ≃ Fin n)

theorem reaches_zero : (P.output e).reaches 0 ↔ P.accepts := by
  rw [output, Panel.reaches_emit, panel, P.network.reach_zero P.positive]
  exact ⟨fun ⟨_,hz,hv⟩ => ⟨_,P.sound hz hv⟩, fun ⟨_,hx⟩ => P.complete hx⟩

theorem reaches_one : (P.output e).reaches 1 := by
  obtain ⟨_,hz,hv⟩ := P.inactive
  obtain ⟨w,hw,he⟩ := P.network.extend hz
  exact (P.panel.reaches_emit e 1).mpr ⟨w,hw,(he.trans hv).le⟩

theorem nonneg {x : Vec n} (h : (P.output e).feasible x) :
    0 ≤ (P.output e).numerator x := by
  rw [output, Panel.numerator_emit]
  exact P.network.nonneg P.positive ((P.panel.feasible_emit e x).mp h)

theorem optimum :
    ∃ x, (P.output e).best x := by
  obtain ⟨x,hx,_⟩ := P.reaches_one e
  exact (P.output e).attained ⟨0,fun _ h => P.nonneg e h⟩ ⟨x,hx⟩

theorem gap {x : Vec n} (hx : (P.output e).best x) :
    ((P.output e).value x = 0 ∧ P.accepts) ∨
    ((P.output e).value x = 1 ∧ ¬P.accepts) := by
  have hn := P.nonneg e hx.1
  have hm {a : ℤ} (h : (P.output e).reaches a) : (P.output e).numerator x ≤ a := by
    obtain ⟨y,hy,he⟩ := h
    exact (((P.output e).value_le _ _).mp (hx.2 y hy)).trans he
  have h₁ := hm (P.reaches_one e)
  have hv : (P.output e).value x = ((P.output e).numerator x : ℚ) := by
    rw [Input.value, show (P.output e).denPred = 0 by rfl]
    simp
  by_cases h : P.accepts
  · have h₀ := hm ((P.reaches_zero e).mpr h)
    exact .inl ⟨by rw [hv,h₀.antisymm hn,Int.cast_zero],h⟩
  · have h₀ : ¬(P.output e).numerator x ≤ 0 := fun he =>
      h ((P.reaches_zero e).mp ⟨x,hx.1,he⟩)
    exact .inr ⟨by rw [hv, show (P.output e).numerator x = 1 by omega, Int.cast_one],h⟩

end Program

end CubicMin.Hard
