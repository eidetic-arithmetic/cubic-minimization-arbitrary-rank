import CubicDualBoxes

/-! The exact finite transference alternative at an integer point.
All constants are uniform in the readings. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open ScaleRows Hyperreal ArchimedeanClass
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem root {B : ℝ*} (hb : Std B) (h : 0 < B) {m : ℕ} (hm : m ≠ 0) :
    ∃ r : ℝ*, Std r ∧ 0 < r ∧ r^m = B := by
  have hp : 0 < stdPart B := by
    rw [← coe_lt_coe,coe_zero,show ↑(stdPart B) = B from hb]
    exact h
  let u := (stdPart B) ^ (m:ℝ)⁻¹
  refine ⟨↑u,Std.real _,?_,?_⟩
  · rw [← coe_zero,coe_lt_coe]
    exact Real.rpow_pos_of_pos hp _
  · change (coeRingHom u)^m = _
    rw [← map_pow,show u^m = stdPart B from Real.rpow_inv_natCast_pow hp.le hm]
    exact hb

theorem c_std (τ : Type) [Fintype τ] : Std (C τ) := ((Std.ofNat 2).near.pow _).part
theorem c_pos (τ : Type) [Fintype τ] : 0 < C τ := pow_pos (by norm_num) _

def Spans (l : τ → Form ι) (x : Space ι) (R : ℝ*) : Prop :=
  ∀ f : Form ι, f ≠ 0 → ∃ z, ZedV z ∧ f z ≠ 0 ∧
    ∀ i, |l i z| ≤ C τ * R * |l i x|

def Obstruction (l : τ → Form ι) (x : Space ι) (m : ℕ) : Prop :=
  ∃ (y : Form ι) (a : Space τ), IntL y ∧ y ≠ 0 ∧ StdV a ∧
    (∀ i, |a i * l i x|^m * gauge x ≤ (C τ)^m) ∧ y = ∑ i, a i • l i

theorem scaled {l : τ → Form ι} (hl : ∀ i, StdL (l i)) (p : ι → τ)
    (hp : ∀ i, l (p i) = coord i) {x : Space ι} (hx : StdV x)
    (hreg : ∀ i, l i x = 0 → l i = 0) {m : ℕ} (hm : m ≠ 0) :
    (∃ R, 0 < R ∧ R^m = gauge x ∧ Spans l x R) ∨ Obstruction l x m := by
  classical
  obtain ⟨R,hr,hR,he⟩ := root (hx.track.gauge.real 0)
    (zero_lt_one.trans_le (le_gauge x)) hm
  let q := fun i => if l i x = 0 then 1 else R * |l i x|
  have hq (i) : 0 < q i := by
    unfold q
    split
    · exact zero_lt_one
    · exact mul_pos hR (abs_pos.mpr ‹_›)
  have hs (i) : Std (q i) := by
    unfold q
    split
    · exact Std.one
    · exact hr.mul (hl i hx).abs
  let d : ScaleRows ι τ := ⟨l,q,hq,hl,hs,p,hp⟩
  by_cases hh : Spans l x R
  · exact Or.inl ⟨R,hR,he,hh⟩
  unfold Spans at hh
  push Not at hh
  obtain ⟨f,hf,hk⟩ := hh
  have hz (z) (h : ZedV z) (hb : Fits (d.read z) (C τ)) : f z = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := hk z h hn
    apply hi.not_ge
    by_cases ha : l i x = 0
    · simp [hreg i ha]
    have ht := hb i
    rw [ScaleRows.eval,abs_div,abs_of_pos (d.pos i)] at ht
    have hu : |l i z| ≤ C τ * q i := (div_le_iff₀ (d.pos i)).mp ht
    rwa [show q i = _ from ite_eq_right ha,← mul_assoc] at hu
  obtain ⟨y,a,hy,hn,ha,hb,hh⟩ := d.alt hf hz
  refine Or.inr ⟨y,a,hy,hn,ha,fun i => ?_,hh⟩
  rw [← he,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hR.le)
  have ht : |a i| * q i ≤ C τ := hb i
  by_cases hu : l i x = 0
  · rw [hu,mul_zero,abs_zero,zero_mul]
    exact (c_pos _).le
  rw [abs_mul,mul_assoc,mul_comm |l i x|]
  rwa [show q i = _ from ite_eq_right hu] at ht

#print axioms scaled
end CubicMin.Pivot
