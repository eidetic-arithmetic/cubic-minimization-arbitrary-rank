import CubicLift

/-! The arbitrary-rank boundary theorem. The flag is stored by its sum d,
an amount s available in every direction of the flag, and the residual z.
Only the number of nonzero coordinates of z is used for termination. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Model
variable {ι κ : Type}

structure Flag (p : Model ι κ) (y d z : Space ι) (s : ℝ*) : Prop where
  real : StdV d
  dir : p.Dir d
  above : Above s z
  tight : ∀ j, p.wall j d = 0 → Huge (p.wall j z)
  flat : p.Orth (y - z) (y - z)
  agrees : ∀ ⦃v⦄, StdV v → p.Dir v → p.Orth d v → p.Orth (y - z) v
  budget : p.F z + s * p.g d z ≤ p.F y

variable {p : Model ι κ} {s r a : ℝ*} {d h y z u v : Space ι}

theorem initial [Fintype ι] (hy : p.Deep y) : ∃ s, p.Flag y 0 y s := by
  obtain ⟨s, hs⟩ := above_exists y
  exact ⟨s, StdV.zero, Dir.zero, hs, fun j _ => hy j, by rw [sub_self]; exact Orth.zero_left,
    fun _ _ _ _ => by rw [sub_self]; exact Orth.zero_left, by simp [g, H, J]⟩

theorem Flag.returns (hf : p.Flag y d z s) (ht : p.Returns y)
    (hv : StdV v) (hv' : p.Dir v) (hc : p.Orth d v) : 0 ≤ p.g v z := by
  rw [← (hf.agrees hv hv' hc).symm.g_move z 1, one_smul, add_sub_cancel]
  exact ht hv hv'

theorem Flag.own (hf : p.Flag y d z s) (ht : p.Returns y) : 0 ≤ p.g d z :=
  hf.returns ht hf.real hf.dir hf.dir.2

theorem Flag.advance [Fintype ι] [Fintype κ] (hp : p.Signs) (hy : p.Deep y)
    (ht : p.Returns y) (ha : Lim a) (he : p.F y ≤ a) (hf : p.Flag y d z s) (pv : Pivot s z r h) :
    ∃ u, p.Flag y u (z - r • h) r := by
  have hg := hf.own ht
  obtain ⟨c, hc, -, hv, hDv, hDh, hhh⟩ :=
    lift_direction hp hf.real hf.dir ha pv hf.tight hg (hf.budget.trans he)
  let v := h + c • d
  have hvr : StdV v := pv.direction.std.add (hf.real.smul hc)
  have hqq : p.Orth (y - z) h := by
    have he' := hf.agrees hvr hv hDv
    have hd' := hf.agrees hf.real hf.dir hf.dir.2
    simpa [v] using (he'.symm.sub (hd'.symm.smul c)).symm
  refine ⟨d + v, hf.real.add hvr, hf.dir.add hv hDv, pv.above, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [map_add] at hj
    have hdj := hf.dir.1 j
    have hvj : 0 ≤ p.wall j v := hv.1 j
    have he0 : p.wall j d = 0 := by linarith
    have he1 : p.wall j v = 0 := by linarith
    dsimp only [v] at he1
    rw [map_add, map_smul, smul_eq_mul, he0, mul_zero, add_zero] at he1
    rw [map_sub, map_smul, smul_eq_mul, he1, mul_zero, sub_zero]
    exact hf.tight j he0
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact (hf.flat.add (hqq.symm.smul r)).symm.add
      (((hqq.add (hhh.smul r)).symm).smul r)
  · intro x hx hx' hx''
    obtain ⟨h1,h2⟩ := hp.split hy hf.real hf.dir hvr hv hx hx' hx''
    have h3 : p.Orth h x := by simpa [v] using h2.sub (h1.smul c)
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact (hf.agrees hx hx' h1).add (h3.smul r)
  · rw [hhh.F_back, sub_eq_add_neg z, ← neg_smul]
    have horth : p.Orth (d + v) h := hDh.add (hhh.add (hDh.smul c))
    rw [horth.g_move, g_add, show v = h + c • d from rfl, g_add p h, g_smul]
    have hs := pv.below.ratio pv.large.pos (Lim.one.add hc.lim)
    have hb := mul_le_mul_of_nonneg_right hs.le hg
    linarith only [hb, hf.budget]

variable [Fintype ι] [Fintype κ]

theorem Flag.finish {d z : Space ι} {s : ℝ*} (hp : p.Signs) (hy : p.Deep y)
    (ht : p.Returns y) (ha : Lim a) (he : p.F y ≤ a) (hf : p.Flag y d z s) :
    ∃ d' z' s', p.Flag y d' z' s' ∧ LimV z' := by
  by_cases hz : LimV z
  · exact ⟨_, _, _, hf, hz⟩
  obtain ⟨r,h,pv⟩ := pivot_exists hf.above hz
  obtain ⟨u, hu⟩ := Flag.advance hp hy ht ha he hf pv
  exact Flag.finish hp hy ht ha he hu
termination_by (support z).card
decreasing_by exact pv.smaller

structure EndFlag (p : Model ι κ) (y d z : Space ι) : Prop where
  real : StdV d
  dir : p.Dir d
  inside : p.Inner d
  finite : LimV z
  shift : p.Dir (y - z)
  agrees : ∀ ⦃v⦄, StdV v → p.Dir v → p.Orth d v → p.Orth (y - z) v
  center : p.g d (shV z) = 0
  sublevel : p.F z ≤ p.F y

/-- No restriction on dimension, number of walls, or the length of the flag. -/
theorem boundary (hp : p.Signs) (hy : p.Deep y) (ht : p.Returns y)
    (ha : Lim a) (he : p.F y ≤ a) : ∃ d z, p.EndFlag y d z := by
  obtain ⟨s, h0⟩ := initial hy
  obtain ⟨d,z,s',hf,hz⟩ := Flag.finish hp hy ht ha he h0
  have hl (j) : Lim (p.wall j z) := ((p.realW j).eval hz.near).lim
  have hg := hf.own ht
  have hpos := mul_nonneg hf.above.1.pos.le hg
  refine ⟨d, z, hf.real, hf.dir, ?_, hz, ⟨?_, hf.flat⟩, hf.agrees, ?_, ?_⟩
  · intro j
    exact (hf.dir.1 j).lt_of_ne (Ne.symm fun h => (hf.tight j h).not_lim (hl j))
  · intro j; rw [map_sub]; exact ((hy j).sub (hl j)).pos.le
  · have hl' : Lim (s' * p.g d z) :=
      (ha.sub (p.nearF hz.near).lim).of_le hpos (by linarith only [hf.budget, he])
    have hN : Near (p.g d z) (p.g d (shV z)) :=
      ((p.nearH hf.real.near hz.near).add (p.nearJ hf.real.near hz.near)).add (p.realL hf.real).near
    exact hN.eq (hf.above.1.cancel hl')
  · exact le_trans (le_add_of_nonneg_right hpos) hf.budget

#print axioms boundary
end CubicMin.Model
