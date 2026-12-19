import CubicCenter

/-! The real singular locus is one linear space W. The simultaneous
quadratic zero locus inside W is a second linear space U. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {a b c r : ℝ*}

theorem quadratic_tail (h : ∀ t : ℝ*, r < t → 0 ≤ a + t * b + t^2 * c) : 0 ≤ c := by
  apply linear_tail (s := max r |a|) (a := b + 1)
  intro t ht
  obtain ⟨hr,ha⟩ := max_lt_iff.mp ht
  have hn := h t hr
  have hp := (abs_nonneg _).trans_lt ha
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [hn, (le_abs_self a).trans_lt ha]

namespace Model
variable {ι κ : Type} {p : Model ι κ} {d x y z w v : Space ι}

/-- The kernel of the polar form at the interior direction. -/
def W (p : Model ι κ) (d : Space ι) : Submodule ℝ* (Space ι) := LinearMap.ker (p.B d)

theorem mem_W : x ∈ p.W d ↔ ∀ v, p.B d x v = 0 := by
  rw [W,LinearMap.mem_ker]
  exact ⟨fun h v => by rw [h]; rfl,fun h => LinearMap.ext h⟩

def U (p : Model ι κ) (d : Space ι) : Submodule ℝ* (Space ι) where
  carrier := {x | x ∈ p.W d ∧ ∀ w ∈ p.W d, p.A x w = 0}
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨(p.W d).add_mem hx hy, fun w hw => ?_⟩
    simp [hx' w hw,hy' w hw]
  zero_mem' := ⟨(p.W d).zero_mem,fun w _ => by simp⟩
  smul_mem' := by
    rintro t x ⟨hx,hx'⟩
    refine ⟨(p.W d).smul_mem t hx,fun w hw => ?_⟩
    simp [hx' w hw]

theorem mem_U : x ∈ p.U d ↔ x ∈ p.W d ∧ ∀ w ∈ p.W d, p.A x w = 0 := Iff.rfl
theorem U_le (p : Model ι κ) (d : Space ι) : p.U d ≤ p.W d := fun _ hx => (mem_U.mp hx).1
theorem Dir.mem (hd : p.Dir d) : d ∈ p.W d := mem_W.mpr hd.2.1

theorem H_zero (hx : x ∈ p.W d) : p.H d x = 0 := by rw [H,mem_W.mp hx,mul_zero]

theorem W_translate (hx : x ∈ p.W d) (t : ℝ*) :
    p.H d (v + t • x) = p.H d v := by
  rw [H_move, p.swap' d v x, mem_W.mp hx, H_zero hx]
  ring

theorem polar_psd (hp : ∀ v, 0 ≤ p.H d v) (hz : p.H d x = 0) : x ∈ p.W d := by
  apply mem_W.mpr
  intro v
  have hh (t : ℝ*) : 0 ≤ t^2 * p.H d v + t * (6 * p.B d x v) := by
    simpa only [H_move,hz,zero_add,add_comm] using hp (x + t • v)
  linarith only [(quadratic_origin hh).2]

variable [Fintype κ]

theorem Signs.inner_singular (hs : p.Signs) (hd : p.Inner d) (hc : p.C d = 0) :
    ∀ v, p.B d d v = 0 := by
  have hp (v : Space ι) : 0 ≤ p.H v d := by
    apply quadratic_tail (a := p.C v) (b := p.H d v) (r := p.margin d v)
    intro t ht
    simpa only [C_move,hc,mul_zero,add_zero] using hs.cubic (hd.tail ht).K
  intro v
  have hh := hp v
  have hn := hp (-v)
  rw [H, p.rot v d d] at hh
  simp only [H, map_neg, LinearMap.neg_apply, p.rot v d d] at hn
  linarith

theorem Signs.psd (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) (x : Space ι) :
    0 ≤ p.H d x := by
  apply linear_tail (a := p.C x) (s := p.margin d x)
  intro t ht
  rw [← hd'.2.C_move]
  exact hs.cubic (hd.tail ht).K

theorem Signs.C_W (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) (hx : x ∈ p.W d) :
    p.C x = 0 := by
  have h (v) (hv : v ∈ p.W d) : 0 ≤ p.C v := by
    have hh := hs.cubic (hd.tail (lt_add_one (p.margin d v))).K
    simpa only [hd'.2.C_move, H_zero hv, mul_zero, add_zero] using hh
  have hn := h (-x) ((p.W d).neg_mem hx)
  simp [C] at hn
  exact le_antisymm hn (h x hx)

theorem Signs.singular (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) :
    x ∈ p.W d ↔ ∀ v, p.B x x v = 0 := by
  constructor
  · intro hx v
    let t := p.margin d x + 1
    have hi : p.Inner (x + t • d) := hd.tail (lt_add_one _)
    have hc : p.C (x + t • d) = 0 := by rw [hd'.2.C_move,hs.C_W hd hd' hx,H_zero hx]; ring
    have h := hs.inner_singular hi hc v
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,p.swap x d v,mem_W.mp hx,hd'.2.1, mul_zero,add_zero] using h
  · intro hx
    apply polar_psd (hs.psd hd hd')
    rw [H, p.rot d x x, hx, mul_zero]

theorem Signs.W_cross (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d)
    (hx : x ∈ p.W d) (hy : y ∈ p.W d) (v : Space ι) : p.B x y v = 0 := by
  have he := (hs.singular hd hd').mp ((p.W d).add_mem hx hy) v
  simp only [map_add,LinearMap.add_apply,p.swap y x v,
    (hs.singular hd hd').mp hx, (hs.singular hd hd').mp hy] at he
  linarith only [he]

theorem Signs.Q_W (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d)
    (hx : x ∈ p.W d) : 0 ≤ p.Q x := by
  have h (v) (hv : v ∈ p.W d) : 0 ≤ p.J d v := by
    apply linear_tail (s := p.margin d v) (a := p.Q v)
    intro t ht
    have hh := hs.quad (hd.tail ht).K (hs.C_W hd hd'
      ((p.W d).add_mem hv ((p.W d).smul_mem t hd'.mem)))
    simpa only [Q_move,show p.Q d = 0 from hd'.2.2,mul_zero,add_zero] using hh
  have hn := h (-x) ((p.W d).neg_mem hx)
  have hp := h x hx
  simp only [J, map_neg, mul_neg, neg_nonneg] at hn
  have hj : p.J d x = 0 := le_antisymm hn hp
  have hi := hd.tail (lt_add_one (p.margin d x))
  have hh := hs.quad hi.K (hs.C_W hd hd'
    ((p.W d).add_mem hx ((p.W d).smul_mem _ hd'.mem)))
  simpa only [Q_move,hj,show p.Q d = 0 from hd'.2.2,mul_zero,add_zero] using hh

theorem Signs.U_iff (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) :
    x ∈ p.U d ↔ x ∈ p.W d ∧ p.Q x = 0 := by
  rw [mem_U]
  refine and_congr_right fun hx => ⟨fun he => he _ hx,?_⟩
  intro he w hw
  have hh (t : ℝ*) : 0 ≤ t^2 * p.Q w + t * p.J w x := by
    simpa only [Q_move,he,zero_add,add_comm] using hs.Q_W hd hd'
      ((p.W d).add_mem hx ((p.W d).smul_mem t hw))
  have h := (quadratic_origin hh).2
  rw [J,p.sym w x] at h
  linarith only [h]

theorem Signs.flat_iff (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) :
    p.Flat d x ↔ x ∈ p.U d := by
  constructor
  · intro hx
    exact (hs.U_iff hd hd').mpr ⟨mem_W.mpr hx.1.1,hx.2.2⟩
  · intro hx
    obtain ⟨hw,hq⟩ := (hs.U_iff hd hd').mp hx
    exact ⟨⟨mem_W.mp hw,(p.sym _ _).trans ((mem_U.mp hx).2 _ hd'.mem)⟩,
      ⟨(hs.singular hd hd').mp hw,hq⟩⟩

theorem Signs.dir_iff (hs : p.Signs) (hd : p.Inner d) (hd' : p.Dir d) :
    p.Dir x ↔ p.K x ∧ x ∈ p.U d := by
  rw [Dir, hs.U_iff hd hd', hs.singular hd hd']
  rfl

#print axioms Signs.singular
#print axioms Signs.flat_iff
end Model
end CubicMin
