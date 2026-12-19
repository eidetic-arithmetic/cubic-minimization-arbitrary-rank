import CubicDirection
import CubicHomogeneous
import CubicLarge

/-! Separation on the original affine chart. The input is a generic
deep point of the relaxation. Its geometry and the existence of short
bases imply a nonempty exact separated factor of the marked cubic. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {x : Space ι}

theorem Conic.image {P : Space ι → Prop} {Q : Space κ → Prop} (L : MapV ι κ)
    (h : Conic P x) (hp : ∀ ⦃v⦄, P v → Q (L v)) : Conic Q (L x) := by
  obtain ⟨d⟩ := h
  refine ⟨d.Ind,d.finite,fun j => L (d.ray j),d.t,fun j => hp (d.good j),d.pos,?_⟩
  conv_rhs => rw [← d.eq,emit_apply,map_sum]
  rw [emit_apply]
  simp only [map_smul]

theorem pack_scale (w : Space (Option ι)) (h : w none ≠ 0) :
    w = w none • aff ((w none)⁻¹ • spatial w) := by
  funext i
  cases i with
  | none => simp
  | some j => simp [spatial_apply,mul_inv_cancel_left₀ h]

theorem Free.not_lim [Fintype ι] [Nonempty ι] (h : Free x) : ¬LimV x := by
  classical
  intro hx
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e := h (l := coord i) (fun j => (unitV_zed j i).rat) (hx i) (unitV i)
  simp [unitV_eq] at e

namespace Model
variable {p : Model ι κ} {y v d z : Space ι} {b : ℝ*}

def rays (p : Model ι κ) (w : Space (Option ι)) : Prop :=
  ∃ v, p.Dir v ∧ AlgV v ∧ w = hor v

structure Chart [Fintype ι] (p : Model ι κ) (y : Space ι) : Prop where
  rational : p.RationalData
  walls : p.IntegralWalls
  lower : p.GridLower
  deep : p.Deep y
  free : Free y
  moves : p.StrictMoves y
  returns : p.Returns y
  bound : ∃ b, Lim b ∧ p.F y ≤ b

variable [Fintype ι] [Fintype κ]

theorem Chart.signs (h : p.Chart y) : p.Signs := h.lower.signs h.walls

theorem Chart.flag (h : p.Chart y) : ∃ d z, p.EndFlag y d z := by
  obtain ⟨_,hb,he⟩ := h.bound
  exact boundary h.signs h.deep h.returns hb he

theorem Chart.regular (h : p.Chart y) : p.Regular := by
  obtain ⟨d,z,hf⟩ := h.flag
  exact hf.regular h.signs h.rational h.free h.moves

theorem Chart.psd (h : p.Chart y) (hf : p.EndFlag y d z) (hv : p.Dir v) :
    p.marked.PSD (hor v) := by
  have hs := (h.signs.flat_iff hf.inside hf.dir).mpr
    ((h.signs.dir_iff hf.inside hf.dir).mp hv).2
  have h0 := h.lower.psd h.walls h.free hf hs hv.1
  have h1 (u) : 0 ≤ p.marked.B (hor v) (aff u) (aff u) := by
    rw [marked_g]
    have hc := h.lower.center h.walls h.free hf hs (u - shV z)
    rw [add_sub_cancel] at hc
    rw [hc];exact h0 _
  intro w
  by_cases he : w none = 0
  · have hw : w = hor (spatial w) := by simpa [he] using pack_split w
    rw [hw,marked_hor]
    exact h0 _
  · have ht := pack_scale w he
    nth_rw 1 2 [ht]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (h1 _)

theorem Chart.directions (h : p.Chart y) (hf : p.EndFlag y d z) :
    Directions p.marked p.rays (aff (shV z)) := by
  refine ⟨hf.finite.near.std.aff,rfl,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨u,-,hu,rfl⟩; exact hu.hor
  · rintro _ ⟨u,-,-,rfl⟩;rfl
  · rintro _ ⟨u,hu,-,rfl⟩;exact h.psd hf hu
  · rintro _ _ ⟨u,hu,-,rfl⟩ ⟨v,hv,-,rfl⟩
    exact (hf.orth h.signs hu hv).marked
  · rintro _ ⟨u,hu,ha,rfl⟩
    rw [marked_g]
    exact h.lower.zero_std h.walls h.free hf ha.std
      ((h.signs.flat_iff hf.inside hf.dir).mpr ((h.signs.dir_iff hf.inside hf.dir).mp hu).2)

theorem Chart.tube (h : p.Chart y) (hf : p.EndFlag y d z) :
    Tube p.marked p.rays (aff y) (hor (y-z)) := by
  have hg := hf.conic h.lower h.walls h.rational h.free h.regular hf.shift
  refine ⟨hg.image hor (fun v hv => ⟨v,hv.1,hv.2,rfl⟩),?_,?_⟩
  · rw [aff_sub,sub_sub_cancel]
    exact hf.finite.aff
  obtain ⟨b,hb,he⟩ := h.bound
  have hh := (h.lower.tube h.walls h.free hf hb he).1
  have hu := h.lower.center h.walls h.free hf hf.flat (z - shV z)
  rw [add_sub_cancel] at hu
  have hg' := hf.shift.2.g_move z 1
  rw [one_smul,add_sub_cancel] at hg'
  rwa [marked_g,hg',hu]

theorem Chart.separate [Nonempty ι] (h : p.Chart y) (hs : ShortAt (aff y)) :
    ∃ d z s, p.EndFlag y d z ∧ Large p.marked p.rays (hor (y-z)) s := by
  obtain ⟨d,z,hf⟩ := h.flag
  have hy : ¬LimV (aff y) := fun hh => h.free.not_lim (fun i => hh (some i))
  obtain ⟨s,hz⟩ := (h.tube hf).separate h.rational.marked (h.directions hf) hy hs
  exact ⟨d,z,s,hf,hz⟩

end Model
#print axioms Model.Chart.separate
end CubicMin
