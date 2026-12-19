import CubicTransference
import CubicFrameInput

/-! A family of rescaled forms, containing the coordinates, embeds
the lattice discretely. Transference gives an integral row expressed
in this family with individually bounded coefficients. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Module
variable {ι τ : Type} [Fintype ι] [Fintype τ]

omit [Fintype τ] in
theorem select {p : Space ι → Prop} (h : ∀ f : Form ι, f ≠ 0 → ∃ x, p x ∧ f x ≠ 0) :
    ∃ u : ι → Space ι, (∀ j, p (u j)) ∧ Function.Injective (emit u) := by
  let v := fun x : {x // p x} => x.val
  obtain ⟨κ,a,-,hs,hi⟩ := exists_linearIndependent' ℝ* v
  have he : Submodule.span ℝ* (Set.range v) = ⊤ := by
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    obtain ⟨x,hx,hne⟩ := h f hf
    exact hne (hk (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩))
  let b := Basis.mk hi (hs.trans he).ge
  let e := (Pi.basisFun ℝ* ι).indexEquiv b
  refine ⟨(v ∘ a) ∘ e,fun j => (a (e j)).property,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [emit_apply] at hx
  exact funext (Fintype.linearIndependent_iff.mp (hi.comp e e.injective) _ hx)

structure ScaleRows (ι τ : Type) where
  l : τ → Form ι
  q : τ → ℝ*
  pos : ∀ i, 0 < q i
  real : ∀ i, StdL (l i)
  scale : ∀ i, Std (q i)
  get : ι → τ
  at_get : ∀ i, l (get i) = coord i

namespace ScaleRows
variable (d : ScaleRows ι τ)

def read : MapV ι τ := LinearMap.pi fun i => (d.q i)⁻¹ • d.l i

omit [Fintype ι] [Fintype τ] in
theorem eval (x : Space ι) (i) : d.read x i = d.l i x / d.q i := by
  change (d.q i)⁻¹ * d.l i x = _
  rw [div_eq_mul_inv,mul_comm]

omit [Fintype ι] [Fintype τ] in
theorem inj : Function.Injective d.read := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  have hh := congrFun hx (d.get i)
  rw [eval,at_get,coord_apply,Pi.zero_apply,div_eq_zero_iff] at hh
  exact hh.resolve_right (d.pos _).ne'

def image : Set (Space τ) := d.read '' {x | ZedV x}

omit [Fintype τ] in
theorem discrete : Discrete d.image := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [eval]
    exact (d.real i (ZedV.std hx)).div (d.scale i)
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ k hk
    exact ⟨_,(ZedV.sub hx (ZedV.smul hy hk)),by rw [map_sub,map_smul]⟩
  · intro B hB
    have hs : StdV (fun i => B * d.q (d.get i)) := fun i => hB.mul (d.scale _)
    obtain ⟨b,hb⟩ := hs.box.exists
    refine ((Set.finite_range (RCF.point (ι := ι) (b := b))).image d.read).subset ?_
    rintro _ ⟨⟨x,hx,rfl⟩,he⟩
    refine ⟨x,RCF.point_of hx (b := b) (fun i => ?_),rfl⟩
    have hh := he (d.get i)
    rw [eval,at_get,coord_apply,abs_div,abs_of_pos (d.pos _)] at hh
    exact ((le_abs_self _).trans (hb i) : B*d.q (d.get i) ≤ b) |>.trans' ((div_le_iff₀ (d.pos _)).mp hh)

omit [Fintype τ] in
theorem miss {n} {f : Form ι} (hf : f ≠ 0)
    (h : ∀ x, ZedV x → Fits (d.read x) (2^n) → f x = 0) : Misses d.image n := by
  obtain ⟨r,hr⟩ := d.read.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr d.inj)
  have he (x) : (f.comp r) (d.read x) = f x :=
    congrArg f (DFunLike.congr_fun hr x)
  obtain ⟨i,hi⟩ : ∃ i, f (unitV i) ≠ 0 := by
    by_contra! hz
    exact hf (LinearMap.ext fun x => by rw [Form.expand];simp [hz])
  refine ⟨f.comp r,⟨_,⟨_,unitV_zed i,rfl⟩,by rwa [he]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ hb
  rw [he]
  exact h x hx hb

def C (τ : Type) [Fintype τ] : ℝ* := 2 ^ Fintype.card τ

theorem alt {f : Form ι} (hf : f ≠ 0)
    (h : ∀ x, ZedV x → Fits (d.read x) (C τ) → f x = 0) :
    ∃ (y : Form ι) (a : Space τ), IntL y ∧ y ≠ 0 ∧ StdV a ∧
      (∀ i, |a i| * d.q i ≤ C τ) ∧ y = ∑ i, a i • d.l i := by
  have hm : Misses d.image (Finset.univ : Finset τ).card := d.miss hf h
  obtain ⟨g,hs,⟨_,⟨x,_,rfl⟩,hne⟩,hz,hg⟩ := transference d.discrete Finset.univ
    (fun _ _ i hi => False.elim (hi (Finset.mem_univ i))) hm
  refine ⟨g.comp d.read,fun i => g (unitV i)/d.q i,
    fun i => hz _ ⟨_,unitV_zed i,rfl⟩,fun he => hne (DFunLike.congr_fun he x),
    fun i => (hs (unitV_std i)).div (d.scale i),fun i => ?_,?_⟩
  · classical
    rw [abs_div,abs_of_pos (d.pos _),div_mul_cancel₀ _ (d.pos _).ne']
    have hh := hg 1 (unitV i) (fun j => by rw [unitV_eq];split <;> simp)
    rwa [mul_one] at hh
  · apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,Form.expand,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [eval,LinearMap.smul_apply,smul_eq_mul];ring

end ScaleRows
#print axioms ScaleRows.alt
end CubicMin.Pivot
