import CubicEnergy

/-! A finite list of positive quadratic forms with controlled energies.
The list may have arbitrary length and the growth rates may coincide. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {f : Marked ι} {u v w x y z : Space ι} {T a b c : ℝ*}

def Marked.PSD (f : Marked ι) (u : Space ι) : Prop := ∀ x, 0 ≤ f.B u x x

theorem Marked.PSD.cauchy (h : f.PSD u) (x y : Space ι) :
    (f.B u x y)^2 ≤ f.B u x x * f.B u y y := by
  have ht (t : ℝ*) : 0 ≤ f.B u x x + 2 * t * f.B u x y + t^2 * f.B u y y := by
    have hh := h (x + t • y)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      f.swap' u y x] at hh
    linarith only [hh]
  rcases (h y).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    have hc : f.B u x y = 0 := by
      by_contra hn
      have ha := ht (-(f.B u x x + 1) / (2*f.B u x y))
      rw [← he,mul_zero,add_zero,mul_comm 2,mul_assoc _ 2,div_mul_cancel₀ _
        (mul_ne_zero (by norm_num) hn)] at ha
      linarith
    simp [hc]
  · have hh := ht (-(f.B u x y) / f.B u y y)
    field_simp at hh
    linarith only [hh]

theorem Marked.PSD.kernel (h : f.PSD u) (he : f.B u x x = 0) (y : Space ι) :
    f.B u x y = 0 := by
  have ht := h.cauchy x y
  rw [he,zero_mul] at ht
  exact sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _))

structure Pencil (f : Marked ι) (σ : Type) (T : ℝ*) where
  dir : σ → Space ι
  size : σ → ℝ*
  height : Huge T
  pos : ∀ i, 0 < size i
  bound : ∀ i, Slow T (size i / T)
  std : ∀ i, StdV (dir i)
  semidef : ∀ i, f.PSD (dir i)
  orth : ∀ i j x, f.B (dir i) (dir j) x = 0

namespace Pencil
variable {p : Pencil f σ T}

def Top (p : Pencil f σ T) (i : σ) : Prop := ¬Small T (p.size i/T)
def Silent (p : Pencil f σ T) (x : Space ι) : Prop := ∀ i y, f.B (p.dir i) x y = 0
def Energy (p : Pencil f σ T) (x : Space ι) : Prop :=
  ∀ i, Slow T (p.size i * f.B (p.dir i) x x)
def Control (p : Pencil f σ T) (x : Space ι) : Prop := SlowV T x ∧ p.Energy x

theorem Top.reverse {i : σ} (h : p.Top i) : Slow T (T/p.size i) := by
  simpa only [inv_div] using ((not_small_iff p.height).mp h).2

theorem Energy.top (h : p.Energy x) {i} (hi : p.Top i) :
    Slow T (T * f.B (p.dir i) x x) := by
  have he := hi.reverse.mul (h i)
  rwa [← mul_assoc,div_mul_cancel₀ _ (p.pos i).ne'] at he

theorem Energy.cross (hx : p.Energy x) (hy : p.Energy y) (i) :
    Slow T (p.size i * f.B (p.dir i) x y) :=
  weighted_slow p.height ((p.semidef i).cauchy x y) (hx i) (hy i)

theorem Energy.sub (hx : p.Energy x) (hy : p.Energy y) : p.Energy (x-y) := by
  intro i
  simpa only [map_sub,LinearMap.sub_apply,mul_sub] using
    ((hx i).sub p.height (hy.cross hx i)).sub p.height
      ((hx.cross hy i).sub p.height (hy i))

theorem Silent.energy (h : p.Silent x) : p.Energy x := by
  intro i;rw [h,mul_zero];exact p.height.slow Lim.zero

theorem Control.sub (hx : p.Control x) (hy : p.Control y) : p.Control (x-y) :=
  ⟨hx.1.sub p.height hy.1,hx.2.sub hy.2⟩

variable [Fintype ι]

theorem control_narrow (p : Pencil f σ T) (hf : f.Real) (h : Narrow T x) :
    p.Control x := by
  refine ⟨h.slow p.height, fun i => ?_⟩
  have ht := hf.2.energy p.height (SlowV.of_lim p.height (p.std i).lim) h h
  have he := (p.bound i).mul ht
  rwa [← mul_assoc,div_mul_cancel₀ _ p.height.pos.ne'] at he

theorem Energy.top_cross (hy : p.Energy y) (hf : f.Real) (hx : Narrow T x)
    {i : σ} (hi : Small T (p.size i / T)) :
    Small T (p.size i * f.B (p.dir i) x y) :=
  weighted_small p.height (p.pos i) hi ((p.semidef i).cauchy _ _)
    (hf.2.energy p.height (SlowV.of_lim p.height (p.std i).lim) hx hx) (hy i)

variable [Fintype σ]
section
omit [Fintype ι]

def long (p : Pencil f σ T) (a : Space σ) : Space ι :=
  ∑ i, (a i * p.size i) • p.dir i

theorem silent_long (p : Pencil f σ T) (a : Space σ) : p.Silent (p.long a) := by
  intro i x
  simp [long, map_sum,LinearMap.sum_apply,p.orth]

def Column (p : Pencil f σ T) (x : Space ι) : Prop :=
  ∃ a : Space σ, ∃ e : Space ι, x = p.long a + e ∧ SlowV T a ∧ p.Control e

def Rest (p : Pencil f σ T) (x : Space ι) : Prop :=
  ∃ a : Space σ, ∃ e : Space ι, x = p.long a + e ∧ SlowV T a ∧ p.Control e ∧
    ∀ i, p.Top i → a i = 0

theorem Column.energy (hx : p.Column x) : p.Energy x := by
  obtain ⟨a,e,rfl,-,he⟩ := hx
  intro i
  simpa only [map_add,LinearMap.add_apply,p.silent_long a i,
    f.swap' (p.dir i) e (p.long a),zero_add,add_zero] using he.2 i

theorem Rest.column (hx : p.Rest x) : p.Column x := by
  obtain ⟨a,e,hx,ha,he,-⟩ := hx
  exact ⟨_,_,hx,ha,he⟩

theorem Rest.sub {e : Space ι} (hx : p.Rest x) (he : p.Control e) : p.Rest (x-e) := by
  obtain ⟨a,u,rfl,ha,hu,h⟩ := hx
  exact ⟨a,u-e,add_sub_assoc ..,ha,hu.sub he,h⟩

theorem long_expansion (p : Pencil f σ T) (a : Space σ) (x y : Space ι) :
    f.B (p.long a) x y = ∑ i, a i * (p.size i * f.B (p.dir i) x y) := by
  simp [long,map_sum,LinearMap.sum_apply,mul_assoc]

theorem slow_long {a : Space σ} (ha : SlowV T a) (hx : p.Energy x) (hy : p.Energy y) :
    Slow T (f.B (p.long a) x y) := by
  rw [long_expansion]
  exact Slow.sum p.height fun i _ => (ha i).mul (hx.cross hy i)

end
theorem small_long {a : Space σ} (hf : f.Real) (ha : SlowV T a) (hz : ∀ i, p.Top i → a i = 0)
    (hx : Narrow T x) (hy : p.Energy y) : Small T (f.B (p.long a) x y) := by
  rw [long_expansion]
  apply Small.sum
  intro i _
  by_cases hi : Small T (p.size i / T)
  · exact (ha i).mul_small (hy.top_cross hf hx hi)
  · rw [hz i hi,zero_mul]; exact Small.zero

theorem Column.slow (hf : f.Real) (hx : p.Column x) (hy : p.Column y) (hz : p.Column z) :
    Slow T (f.B x y z) := by
  have hyy := hy.energy
  have hzz := hz.energy
  obtain ⟨a,e,rfl,ha,he⟩ := hx
  obtain ⟨b,l,rfl,hb,hl⟩ := hy
  obtain ⟨c,m,rfl,hc,hm⟩ := hz
  rw [map_add f.B,LinearMap.add_apply,LinearMap.add_apply]
  apply (slow_long ha hyy hzz).add p.height
  rw [map_add (f.B e),LinearMap.add_apply,f.swap e (p.long b)]
  apply (slow_long hb he.2 hzz).add p.height
  rw [map_add,f.swap' e l (p.long c),f.swap e (p.long c)]
  exact (slow_long hc he.2 hl.2).add p.height (hf.2.slow p.height he.1 hl.1 hm.1)

theorem mixed_small (hf : f.Real) (hx : Narrow T x) (hy : p.Rest y) (hz : p.Rest z) :
    Small T (f.B x y z) := by
  have hzz := hz.column.energy
  obtain ⟨b,l,rfl,hb,hl,hb'⟩ := hy
  obtain ⟨c,m,rfl,hc,hm,hc'⟩ := hz
  rw [map_add (f.B x),LinearMap.add_apply,f.swap x (p.long b)]
  apply (small_long hf hb hb' hx hzz).add
  rw [map_add,f.swap' x l (p.long c),f.swap x (p.long c)]
  exact (small_long hf hc hc' hx hl.2).add (hf.2.small p.height (hx.small p.height) hl.1 hm.1)

end Pencil
#print axioms Pencil.mixed_small
end CubicMin
