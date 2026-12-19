import CubicPencil

/-! A single top scale. The leading span and the joint kernel of its
pencil suffice, independently of all ties among the lower levels. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

variable {ι σ : Type} {T : ℝ*} {u v w : Space ι} {f : Marked ι} {d : Split ι}
variable {p : Pencil f σ T}

theorem Narrow.of_normalized (hT : Huge T) {i : ι} (hn : u i ≠ 0) (hv : NearV ((u i)⁻¹ • u) v)
    (hu : Slow T (T*(u i)^2)) : Narrow T u := by
  intro j
  have hh := (hv j).lim
  change Lim ((u i)⁻¹ * u j) at hh
  have he := hu.mul (hT.slow hh).sq
  convert he using 1
  field_simp

namespace Pencil

structure Adapted (p : Pencil f σ T) (d : Split ι) : Prop where
  real : d.Real
  admissible : f.Admissible d
  silent : ∀ x, p.Silent (d.A x)
  high : ∀ i, p.Top i → d.A (p.dir i) = p.dir i
  low : ∀ i, Small T (p.size i / T) → d.A (p.dir i) = 0
  detect : ∀ v, (∀ i, p.Top i → f.B (p.dir i) v v = 0) → d.Y v = 0

theorem Adapted.value (h : p.Adapted d) {i} (hi : p.Top i) (u : Space ι) :
    f.B (p.dir i) (d.Y u) (d.Y u) = f.B (p.dir i) u u := by
  simpa only [h.high i hi] using (h.admissible.active (p.dir i) u u).symm

variable [Fintype ι]

theorem Adapted.narrow (h : p.Adapted d) (hf : f.Real) (hu : p.Energy u) :
    Narrow T (d.Y u) := by
  by_cases hz : d.Y u = 0
  · intro i
    simpa [hz] using p.height.slow Lim.zero
  obtain ⟨j,v,hn,hv,hj,-⟩ := normalize_nonzero hz
  have hy : d.Y v = v := by
    have he := h.real.2.eval hv
    rw [map_smul,d.YY] at he
    exact funext fun i => (he i).eq (hv i)
  have hh : ¬∀ i, p.Top i → f.B (p.dir i) v v = 0 := by
    intro he
    have h0 := h.detect v he
    rw [hy] at h0
    exact zero_ne_one ((congrFun h0 j).symm.trans hj)
  push Not at hh
  obtain ⟨i,hi,hne⟩ := hh
  have hc := (hf.2.eval (p.std i).near hv hv).inv hne
  have hs := (hu.top hi).mul (p.height.slow hc.lim)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.value hi] at hs
  have hz' : f.B (p.dir i) u u ≠ 0 := by
    have he := (hf.2.eval (p.std i).near hv hv).ne_zero hne
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h.value hi] at he
    exact fun ha => he (by simp only [ha,mul_zero])
  apply Narrow.of_normalized p.height hn hv
  convert hs using 1
  field_simp

variable [Fintype σ]

theorem Adapted.rest (h : p.Adapted d) (hx : p.Column u) : p.Rest (d.R u) := by
  classical
  obtain ⟨a,e,rfl,ha,he⟩ := hx
  let b := fun i => if p.Top i then 0 else a i
  have he' : p.Control (d.A e) :=
    ⟨fun j => (h.real.1.row j).slow p.height he.1,(h.silent e).energy⟩
  have hz : d.R (p.long a) = p.long b := by
    rw [long,map_sum,long]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,Split.R_apply]
    by_cases hi : p.Top i
    · simp [b,hi,h.high i hi]
    · have hl : Small T (p.size i / T) := Classical.byContradiction hi
      simp [b,hi,h.low i hl]
  refine ⟨b,e - d.A e,?_,?_,he.sub he',fun i hi => by simp [b,hi]⟩
  · rw [map_add,hz,Split.R_apply]
  · intro i
    dsimp [b]
    split
    · exact p.height.slow Lim.zero
    · exact ha _

theorem Adapted.neutral (h : p.Adapted d) (hf : f.Real) (hx : p.Column u) :
    p.Rest (d.N u) :=
  (h.rest hx).sub (p.control_narrow hf (h.narrow hf hx.energy))

theorem Adapted.error (h : p.Adapted d) (hf : f.Real)
    (hu : p.Column u) (hv : p.Column v) (hw : p.Column w) :
    Small T (f.B u v w - (f.initial d).B u v w) := by
  have h1 := mixed_small hf (h.narrow hf hu.energy) (h.rest hv) (h.rest hw)
  have h2 := mixed_small hf (h.narrow hf hv.energy) (h.neutral hf hu) (h.rest hw)
  have h3 := mixed_small hf (h.narrow hf hw.energy) (h.neutral hf hu) (h.neutral hf hv)
  rw [f.swap] at h2
  rw [f.swap,f.swap' (d.N u)] at h3
  have he (x) : d.Y x = d.R x - d.N x := by rw [Split.R_apply,Split.N_apply,sub_sub_cancel]
  rw [he u,map_sub,LinearMap.sub_apply,LinearMap.sub_apply] at h1
  rw [he v,map_sub,LinearMap.sub_apply] at h2
  rw [he w,map_sub] at h3
  rw [h.admissible.expand,Marked.initial_B,add_sub_add_left_eq_sub]
  simpa only [sub_add_sub_cancel] using (h1.add h2).add h3

end Pencil
#print axioms Pencil.Adapted.error
end CubicMin
