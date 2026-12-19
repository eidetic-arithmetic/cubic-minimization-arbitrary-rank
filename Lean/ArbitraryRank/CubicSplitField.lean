import CubicFactorField
import CubicLarge

/-! Algebraic representatives of a separated pencil. Only the active
range and the transverse kernel matter. A linear retraction of the
coefficient field respects the linearized symmetry equations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} {f : Marked ι} {d : Split ι} {D : Op ι}
  {P : Space ι → Prop} {a q x : Space ι}

def Split.Alg (d : Split ι) : Prop := AlgMap d.A ∧ AlgMap d.Y

namespace AlgRet
variable (π : AlgRet)

theorem span (hp : ∀ ⦃v⦄, P v → AlgV v) (hx : x ∈ Submodule.span ℝ* {v | P v}) :
    π.vec x ∈ Submodule.span ℝ* {v | P v} := by
  suffices ∀ t : ℝ*, π.vec (t • x) ∈ Submodule.span ℝ* {v | P v} by
    simpa only [one_smul] using this 1
  induction hx using Submodule.span_induction with
  | mem v hv =>
    intro t
    have he : π.vec (t • v) = π.val t • v := by
      funext i
      change π.val (t * v i) = π.val t * v i
      rw [mul_comm t,π.hom (hp hv i),mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  | zero =>
    intro t
    have he : π.vec (0 : Space ι) = 0 := π.fixed AlgV.zero
    rw [smul_zero,he];exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    intro t
    have he : π.vec (t • (v+w)) = π.vec (t • v) + π.vec (t • w) := by
      rw [smul_add]; exact funext fun i => map_add π.val _ _
    rw [he];exact Submodule.add_mem _ (hv t) (hw t)
  | smul s v _ hv =>
    intro t
    rw [smul_smul];exact hv _

variable [Fintype ι]

theorem project_span (hp : ∀ ⦃v⦄, P v → AlgV v)
    (hd : ∀ x, D x ∈ Submodule.span ℝ* {v | P v}) (x) :
    π.project D x ∈ Submodule.span ℝ* {v | P v} := by
  rw [← unitV_sum x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,π.project_apply D (unitV_alg i)]
  exact Submodule.smul_mem _ _ (π.span hp (hd _))

theorem project_symmetry (hf : f.Rational) (h : f.Symmetry D) :
    f.Symmetry (π.project D) := by
  constructor
  · intro x
    rw [← unitV_sum x,map_sum,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul,map_smul,π.project_apply D (unitV_alg i),← π.form hf.1.alg,
      h.1,map_zero,smul_zero]
  · apply Trilin.vanish
    intro i j k
    have he := congrArg π.val (h.2 (unitV i) (unitV j) (unitV k))
    rw [Marked.jet_apply,map_add,map_add,map_zero] at he
    have ha : AlgL ((f.B.flip (unitV j)).flip (unitV k)) :=
      fun _ hx => hf.alg hx (unitV_alg j) (unitV_alg k)
    have hb : AlgL ((f.B (unitV i)).flip (unitV k)) :=
      fun _ hx => hf.alg (unitV_alg i) hx (unitV_alg k)
    have hc : AlgL (f.B (unitV i) (unitV j)) :=
      fun _ hx => hf.alg (unitV_alg i) (unitV_alg j) hx
    rw [Marked.jet_apply,π.project_apply D (unitV_alg i),
      π.project_apply D (unitV_alg j),π.project_apply D (unitV_alg k)]
    rw [← π.form hc]
    have he1 := π.form ha (D (unitV i))
    have he2 := π.form hb (D (unitV j))
    simp only [LinearMap.flip_apply] at he1 he2
    rw [he1,he2] at he
    exact he

end AlgRet

variable [Fintype ι]

theorem Large.projected (h : Large f P q d) (hf : f.Rational) (hr : f.Faithful)
    (hp : ∀ ⦃v⦄, P v → AlgV v) (π : AlgRet) :
    d.Triangular (π.project d.E) := by
  have hb := h.separated.factor.alg hf hr
  have h1 (x) : π.project d.E x = (3 : ℝ*) • π.project d.A x - d.block x := by
    have he : π.project d.E = (3 : ℝ*) • π.project d.A - d.block := by
      apply MapV.ext_units
      intro i
      have hv := unitV_alg i
      rw [π.project_apply _ hv,LinearMap.sub_apply,LinearMap.smul_apply,π.project_apply _ hv]
      have hh : d.E (unitV i) = (3 : ℝ*) • d.A (unitV i) - d.block (unitV i) := by
        rw [Split.E_apply,Split.block_apply]
        funext j;simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul];ring
      rw [hh]
      funext j
      change π.val (3 * d.A (unitV i) j - d.block (unitV i) j) =
        3 * π.val (d.A (unitV i) j) - d.block (unitV i) j
      rw [map_sub,π.hom (show Alg 3 from RatVal.alg ⟨3, by norm_num⟩)]
      exact congrArg (_ - ·) (congrFun (π.fixed (hb hv)) j)
    rw [he];rfl
  have h2 (x) : d.block (π.project d.A x) = π.project d.A x := by
    have he : d.block.comp (π.project d.A) = π.project d.A := by
      apply MapV.ext_units
      intro i
      rw [LinearMap.comp_apply,π.project_apply _ (unitV_alg i),← π.map hb,d.blockA]
    exact DFunLike.congr_fun he x
  have hy : Submodule.span ℝ* {u | P u} ≤ LinearMap.ker d.Y :=
    Submodule.span_le.mpr fun _ hu => h.along hu
  have h3 (x) : d.Y (π.project d.A x) = 0 := hy (π.project_span hp h.span x)
  have h4 (x) : d.N (π.project d.A x) = 0 := by
    rw [Split.N_apply,sub_sub,← Split.block_apply,h2,sub_self]
  constructor
  · intro x
    have hv : Submodule.span ℝ* {u | P u} ≤ LinearMap.ker (π.project d.A - d.A) := by
      apply Submodule.span_le.mpr
      intro u hu
      have hh : d.A u = d.block u := by rw [Split.block_apply,h.along hu,add_zero]
      change u ∈ LinearMap.ker (π.project d.A - d.A)
      rw [LinearMap.mem_ker,LinearMap.sub_apply,π.project_apply _ (hp hu),hh,π.fixed (hb (hp hu)),sub_self]
    have hh := LinearMap.mem_ker.mp (hv (h.span x))
    rw [LinearMap.sub_apply,d.AA,sub_eq_zero] at hh
    rw [h1,hh,d.blockA]
    funext i;simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring
  · intro x
    rw [h1,map_sub,map_smul,h3,d.Yblock,smul_zero,zero_sub]
  · intro x
    simp [h1,Split.block_apply d (d.N x),h4]

theorem Large.algebraic (h : Large f P q d) (hf : f.Rational) (hr : f.Faithful)
    (hp : ∀ ⦃v⦄, P v → AlgV v) : ∃ d', d'.Alg ∧ Large f P q d' := by
  obtain ⟨π⟩ := has_algRet
  have ht := h.projected hf hr hp π
  have hd := π.project_alg d.E
  have hb := ht.split_real hd.std
  refine ⟨ht.split,⟨?_,?_⟩,hb,?_,?_,?_,?_,?_⟩
  · intro v hv
    exact ((hd (hd hv)).add (hd hv)).smul (Alg.one.div (RatVal.alg ⟨6,by norm_num⟩))
  · intro v hv
    exact ((hd (hd hv)).sub ((hd hv).smul (RatVal.alg ⟨2,by norm_num⟩))).smul
      (Alg.one.div (RatVal.alg ⟨3,by norm_num⟩))
  · apply Marked.Symmetry.separated
    rw [ht.split_E];exact π.project_symmetry hf h.separated.symmetry
  · obtain ⟨u,hu,hn,he⟩ := h.witness
    exact ⟨u,hu,hn,by simpa only [he] using ht.fix_A u⟩
  · intro x
    rw [← ht.same_A];exact h.span _
  · intro u hu
    rw [← ht.fix_Y,h.along hu,map_zero]
  · intro v hv hy
    simpa only [map_zero,ht.fix_Y] using hb.2.eval (h.narrow hv hy)

#print axioms Large.algebraic
end CubicMin
