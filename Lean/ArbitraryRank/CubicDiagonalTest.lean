import CubicProbe
import CubicRealRoots

/-! Passing a countable family of finite tests along one sequence.
The diagonal choice keeps invertibility and all fixed gap tests together. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι κ : Type} {u : ℕ → Space ι} {v : Space ι} {f : ℕ → ℝ*} {x T : ℝ*}

theorem diagonal_select {α : Type*} [Nonempty α] {P : ℕ → ℕ → α → Prop}
    (h : ∀ r, ∀ᶠ b in along, ∃ a, P b r a) :
    ∃ (r : ℕ → ℕ) (a : ℕ → α), (∀ m, ∀ᶠ b in along, m ≤ r b) ∧
      ∀ᶠ b in along, P b (r b) (a b) := by
  classical
  let R := fun b m => ∃ a, P b m a
  let r := fun b => Nat.findGreatest (R b) b
  have hp (b) : ∃ a, R b (r b) → P b (r b) a := by
    by_cases hh : R b (r b)
    · obtain ⟨a,ha⟩ := hh
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Classical.arbitrary α,fun hr => (hh hr).elim⟩
  choose a ha using hp
  refine ⟨r,a,?_,?_⟩
  · intro m
    filter_upwards [eventually_nat m,h m] with b hb he
    exact Nat.le_findGreatest (P := R b) hb he
  · filter_upwards [h 0] with b hb
    exact ha b (Nat.findGreatest_spec (P := R b) (Nat.zero_le b) hb)

theorem Track.abs (h : Track f x) : Track (fun n => |f n|) |x| := by
  obtain ⟨a,ha⟩ := of_std_track (f := fun n => |f n|) fun n => (h.real n).abs
  suffices a = |x| by rwa [← this]
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp]
    exact (ha.eq h).mpr ((h.nonneg.mp hp).mono fun _ hi => abs_of_nonneg hi)
  · rw [abs_of_nonpos hn]
    exact (ha.eq h.neg).mpr (((h.le Std.zero.track).mp hn).mono fun _ hi => abs_of_nonpos hi)

variable [Fintype ι]

def gauge (x : Space ι) : ℝ* := 1 + ∑ i, |x i|

theorem le_gauge (v : Space ι) : 1 ≤ gauge v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem TrackV.gauge (hu : TrackV u v) :
    Track (fun b => CubicMin.gauge (u b)) (CubicMin.gauge v) :=
  Std.one.track.add (Track.sum (u := fun b i => |u b i|) fun i _ => (hu i).abs)

theorem LimV.gauge (hT : Huge T) (hv : LimV (T⁻¹ • v)) :
    Lim (T⁻¹ * CubicMin.gauge v) := by
  have he (i) : Lim (T⁻¹ * |v i|) := by
    apply Lim.of_abs_le (hv i).abs
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_abs,le_refl]
  rw [CubicMin.gauge,mul_add,Finset.mul_sum,mul_one]
  exact hT.inv.lim.add (Lim.sum fun i _ => he i)

theorem TrackV.lin {X : ℕ → Entries ι κ} {A : Entries ι κ} (h : TrackV X A)
    (hu : TrackV u v) : TrackV (fun b => CubicMin.lin (X b) (u b)) (CubicMin.lin A v) := by
  intro i
  simp only [lin_apply]
  exact Track.sum (u := fun b j => u b j * X b (i,j)) fun j _ => (hu j).mul (h _)

theorem TrackV.injective [Fintype κ] {X : ℕ → Entries ι κ} {A : Entries ι κ}
    (h : TrackV X A) (he : ∀ᶠ b in along, Function.Injective (CubicMin.lin (X b))) :
    Function.Injective (CubicMin.lin A) := by
  intro x y hxy
  obtain ⟨u,hu⟩ := trackV x
  obtain ⟨w,hw⟩ := trackV y
  exact (hu.eq hw).mpr ((he.and (((h.lin hu).eq (h.lin hw)).mp hxy)).mono fun _ h => h.1 h.2)

theorem TrackV.col {X : ℕ → Entries ι κ} {A : Entries ι κ} (h : TrackV X A) (j : ι) :
    TrackV (fun b => CubicMin.lin (X b) (unitV j)) (CubicMin.lin A (unitV j)) :=
  h.lin (unitV_std j).track

end CubicMin
