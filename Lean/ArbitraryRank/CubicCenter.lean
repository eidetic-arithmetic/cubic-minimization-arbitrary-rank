import CubicGlobal

/-! The common center follows from the finite residual. At this stage
the actual lattice points have been replaced by the finite return tests. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
open Filter
variable {ι κ : Type} {p : Model ι κ} {x v y z u d : Space ι} {t a b : ℝ*}

def Flat (p : Model ι κ) (d v : Space ι) : Prop := p.Orth d v ∧ p.Orth v v

theorem Flat.neg (hv : p.Flat d v) : p.Flat d (-v) := by
  have h1 := hv.1.symm.smul (-1)
  have h2 := (hv.2.smul (-1)).symm.smul (-1)
  exact ⟨by simpa using h1.symm, by simpa using h2⟩

theorem Flat.shift (hd : p.Orth d d) (hv : p.Flat d v) (t : ℝ*) :
    p.Flat d (v + t • d) := by
  have h0 := (hv.1.symm.add (hd.smul t)).symm
  exact ⟨h0, (hv.2.add (hv.1.smul t)).symm.add (h0.smul t)⟩

theorem g_neg (p : Model ι κ) (v x : Space ι) : p.g (-v) x = - p.g v x := by
  simpa using p.g_smul v x (-1)

theorem H_first_smul (p : Model ι κ) (v x : Space ι) (t : ℝ*) :
    p.H (t • v) x = t * p.H v x := by
  simp only [H, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable [Fintype κ]

def margin (p : Model ι κ) (d x : Space ι) : ℝ* :=
  ∑ j, |p.wall j x / p.wall j d|

theorem margin_std (p : Model ι κ) (hd : StdV d) (hx : StdV x) : Std (p.margin d x) :=
  Std.sum fun j _ => (((p.realW j hx).div (p.realW j hd)).abs)

theorem Inner.tail (hd : p.Inner d) (ht : p.margin d x < t) : p.Inner (x + t • d) := by
  intro j
  have hh : -(p.wall j x) / p.wall j d < t := by
    rw [neg_div]
    exact lt_of_le_of_lt ((neg_le_abs _).trans
      (Finset.single_le_sum (f := fun j => |p.wall j x / p.wall j d|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))) ht
  rw [map_add,map_smul,smul_eq_mul]
  exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ (hd j)).mp hh) |>.trans_eq (add_comm _ _)

theorem Inner.move_std (hd : p.Inner d) (hd' : StdV d) (hx : StdV x) :
    ∃ t, Std t ∧ p.Inner (x + t • d) :=
  ⟨_, (p.margin_std hd' hx).add Std.one, hd.tail (lt_add_one _)⟩

variable [Fintype ι]

theorem GridLower.zero_std (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (hv : StdV v) (hv' : p.Flat d v) :
    p.g v (shV z) = 0 := by
  have ha (w) (hw : StdV w) (hw' : p.Flat d w) : 0 ≤ p.g w (shV z) := by
    obtain ⟨s,hs,hk⟩ := hf.inside.move_std hf.real hw
    have he := hw'.shift hf.dir.2 s
    have hh := h.global_sign hi hy hf (hw.add (hf.real.smul hs)) ⟨hk.K,he.2⟩ he.1 (shV z)
    simpa only [g_add,g_smul,hf.center,mul_zero,add_zero] using hh
  exact le_antisymm (neg_nonneg.mp (by rw [← g_neg]; exact ha _ hv.neg hv'.neg)) (ha _ hv hv')

theorem GridLower.center_std (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (hv : StdV v) (hv' : p.Flat d v) (x : Space ι) :
    p.g v (shV z + x) = p.H v x := by
  obtain ⟨s,hs,hk⟩ := hf.inside.move_std hf.real hv
  have he := hv'.shift hf.dir.2 s
  have hs' := hv.add (hf.real.smul hs)
  have h1 := (stationary (h.global_sign hi hy hf hs' ⟨hk.K,he.2⟩ he.1)
    (h.zero_std hi hy hf hs' he) x).2
  have h2 := (stationary (h.global_sign hi hy hf hf.real hf.dir hf.dir.2) hf.center x).2
  rw [g_add, g_smul, h2, H_add, H_first_smul] at h1
  exact add_right_cancel h1

omit [Fintype κ] in
theorem trackFlat {f : ℕ → Space ι} (hd : StdV d) (hw : TrackV f v) (hv : p.Flat d v) :
    ∀ᶠ n in along, p.Flat d (f n) :=
  (p.trackOrth hd.track hw hv.1).and (p.trackOrth hw hw hv.2)

theorem GridLower.center (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (hv : p.Flat d v) (x : Space ι) :
    p.g v (shV z + x) = p.H v x := by
  obtain ⟨f,hv'⟩ := trackV v
  obtain ⟨u,hx⟩ := trackV x
  have hH := (Std.ofNat 3).track.mul (p.realB.onTrack hv' hx hx)
  apply ((p.trackg hv' (hf.finite.near.std.track.add hx)).eq hH).mpr
  filter_upwards [trackFlat hf.real hv' hv] with n hn
  exact h.center_std hi hy hf (hv'.std n) hn _

theorem GridLower.psd (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (hv : p.Flat d v) (hK : p.K v) (x : Space ι) :
    0 ≤ p.H v x := by
  obtain ⟨f,hv'⟩ := trackV v
  obtain ⟨u,hx⟩ := trackV x
  apply ((Std.ofNat 3).track.mul (p.realB.onTrack hv' hx hx)).nonneg.mpr
  filter_upwards [trackFlat hf.real hv' hv, (p.trackK hv').mp hK] with n hn hk
  exact (stationary (h.global_sign hi hy hf (hv'.std n) ⟨hk,hn.2⟩ hn.1)
    (h.zero_std hi hy hf (hv'.std n) hn) (u n)).1

omit [Fintype κ] [Fintype ι] in
theorem EndFlag.flat (hf : p.EndFlag y d z) : p.Flat d (y-z) :=
  ⟨(hf.agrees hf.real hf.dir hf.dir.2).symm, hf.shift.2⟩

theorem GridLower.tube (h : p.GridLower) (hi : p.IntegralWalls)
    (hy : Free y) (hf : p.EndFlag y d z) (ha : Lim a) (he : p.F y ≤ a) :
    Lim (p.H (y-z) (z-shV z)) ∧ p.F y = p.F z + p.H (y-z) (z-shV z) := by
  have hz := h.center hi hy hf hf.flat (z-shV z)
  rw [add_sub_cancel] at hz
  have hu := hf.shift.2.F_move z 1
  rw [one_smul, add_sub_cancel, one_mul,hz] at hu
  have hh := h.psd hi hy hf hf.flat hf.shift.1 (z-shV z)
  exact ⟨(ha.sub (p.nearF hf.finite.near).lim).of_le hh (by linarith only [hu,he]),hu⟩

#print axioms GridLower.center
#print axioms GridLower.tube
end CubicMin.Model
