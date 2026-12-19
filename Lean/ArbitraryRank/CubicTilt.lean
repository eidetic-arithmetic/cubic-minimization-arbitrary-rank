import CubicTrials

/-! A tilt acts by fixed scalars on the prescribed rays. Each such
translate remains a controlled column of the same pencil. Combining
trials at different tilts therefore separates the original pencil. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {f : Marked ι} {x q a w : Space ι}
  {T : ℝ*} {P : Space ι → Prop} {g : Op ι}

/-- An ordinary real symmetry acting by nonzero scalars on each ray. -/
structure Tilt (f : Marked ι) (P : Space ι → Prop) (g : Op ι) : Prop where
  std : StdMap g
  preserves : ∀ x y z, f.B (g x) (g y) (g z) = f.B x y z
  scalar : ∀ ⦃v⦄, P v → ∃ c, Std c ∧ c ≠ 0 ∧ g v = c • v

def Tilted (f : Marked ι) (P : Space ι → Prop) (x w : Space ι) : Prop :=
  ∃ g, Tilt f P g ∧ g x = w

variable [Fintype ι] [Fintype σ] {p : Pencil f σ T} {D : FrameBook ι}

theorem Tilt.column (h : Tilt f P g) (hp : ∀ i, P (p.dir i))
    (hx : p.Column x) : p.Column (g x) := by
  choose c hc hn he using fun i => h.scalar (hp i)
  obtain ⟨b,e,rfl,hb,hw,hu⟩ := hx
  have hl : g (p.long b) = p.long (fun i => b i * c i) := by
    rw [Pencil.long,map_sum,Pencil.long]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,he,smul_smul,mul_right_comm]
  refine ⟨_,g e,by rw [map_add,hl],fun i => (hb i).mul (p.height.slow (hc i).lim),
    fun j => (h.std.row j).slow p.height hw,?_⟩
  intro i
  have hz := h.preserves (p.dir i) e e
  rw [he,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul] at hz
  have he' := hu i
  rw [← hz,mul_left_comm] at he'
  have hc' := (p.height.slow (hc i).inv.lim).mul he'
  rwa [inv_mul_cancel_left₀ (hn i)] at hc'

theorem Pencil.trials (p : Pencil f σ T) (hf : f.Real) (c : Duals p.dir) (hs : ∀ i, 1 ≤ p.size i)
    {good : Space ι → Prop} (ht : D.Trials good)
    (hc : ∀ ⦃w⦄, good w → LimV (T⁻¹ • w) ∧ p.Column w) :
    ∃ w, p.Column w ∧ ShortBasis T w := by
  let obs := fun (s : Space σ) (x : Space ι) (i : σ ⊕ ι ⊕ σ) =>
    match i with
    | .inl j => c.read x j / s j
    | .inr (.inl j) => c.residual x j
    | .inr (.inr j) => s j * f.B (p.dir j) x x
  obtain ⟨s,hw⟩ := trackV p.size
  have ho : Observes (fun n => obs (s n)) (obs p.size) := by
    intro u x hu j
    rcases j with j|j|j
    · exact (c.coeff.std.onTrack hu j).div (hw j)
    · exact c.alg_residual.std.onTrack hu j
    · exact (hw j).mul (hf.2.onTrack (p.std j).track hu hu)
  have hg : ∀ ⦃x⦄, good x → LimV (T⁻¹ • x) ∧ SlowV T (obs p.size x) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hc hx
    refine ⟨h1,?_⟩
    obtain ⟨ha,hb⟩ := h2.read c hs
    rintro (i|i|i)
    · exact ha i
    · exact hb i
    · exact h2.energy i
  obtain ⟨w,hw',h'⟩ := ht.relax p.height ho hg
  exact ⟨w,of_read c (fun i => hw' (.inl i)) (fun j => hw' (.inr (.inl j)))
    (fun i => hw' (.inr (.inr i))),h'⟩

omit [Fintype σ] in
theorem Tube.tilted (hx : Tube f P x q) (hf : f.Rational)
    (h : Directions f P a) (hn : ¬LimV x) (ht : D.Trials (Tilted f P x)) :
    ∃ d, Large f P q d := by
  apply hx.by_column hf h hn
  intro b c T hT hm
  apply (b.pencil h hT hm).trials hf.real c (fun i => le_max_left _ _) ht
  rintro _ ⟨g,hg,rfl⟩
  rw [← map_smul]
  exact ⟨fun i => ((hg.std.row i).eval (b.growth h hT hm hx.finite).near).lim,
    hg.column b.good (b.column h hf.real hT hm hx)⟩

#print axioms Tube.tilted
end CubicMin
