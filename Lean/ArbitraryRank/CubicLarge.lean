import CubicTube

/-! Separation from the sole arithmetic input of short bases.
The conclusion is intrinsic to the original affine coordinates.
A limited vector of bounded cost has infinitesimal transverse part. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} {f : Marked ι} {P : Space ι → Prop} {x q a : Space ι}
  {T : ℝ*} {d : Split ι}

def ShortAt [Fintype ι] (x : Space ι) : Prop :=
  ∀ ⦃T : ℝ*⦄, Huge T → LimV (T⁻¹ • x) → ShortBasis T x

structure Large (f : Marked ι) (P : Space ι → Prop) (q : Space ι) (d : Split ι) : Prop where
  real : d.Real
  separated : f.Separated d
  witness : ∃ u, P u ∧ u ≠ 0 ∧ d.A u = u
  span : ∀ v, d.A v ∈ Submodule.span ℝ* {u | P u}
  along : ∀ ⦃u⦄, P u → d.Y u = 0
  narrow : ∀ ⦃v⦄, LimV v → Lim (f.B q v v) → TinyV (d.Y v)

theorem Decomposition.growth (b : Decomposition P q) (h : Directions f P a) (ht : Huge T)
    (hm : ∀ i, b.t i ≤ T) (he : LimV (x-q)) : LimV (T⁻¹ • x) := by
  have hl : LimV (T⁻¹ • b.t) := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    exact Lim.one.of_le (div_nonneg (b.pos i).le ht.pos.le) ((div_le_one ht.pos).mpr (hm i))
  have hh := lim_emit (fun i => (h.alg (b.good i)).std) hl
  rw [map_smul,b.eq] at hh
  simpa only [smul_sub,sub_add_cancel] using (he.smul ht.inv.lim).add hh

theorem top_one {σ : Type} {p : Pencil f σ T} {i : σ} (h : p.size i = T) : p.Top i := by
  intro hs
  have he := hs.tiny p.height
  rw [h,div_self p.height.pos.ne'] at he
  exact one_ne_zero (Std.one.near.eq he)

variable [Fintype ι]

theorem Tube.by_column (hx : Tube f P x q) (hf : f.Rational)
    (h : Directions f P a) (hn : ¬LimV x)
    (hs : ∀ (b : Decomposition P q) (_c : Duals b.ray) (T : ℝ*)
      (ht : Huge T) (hm : ∀ i, b.t i ≤ T), ∃ w, (b.pencil h ht hm).Column w ∧ ShortBasis T w) : ∃ d, Large f P q d := by
  classical
  obtain ⟨b,⟨c⟩⟩ := hx.gen.duals h.alg
  obtain ⟨i,ht,hm⟩ := b.maximum h hx.finite hn
  let p := b.pencil h ht hm
  obtain ⟨w,hc,hh⟩ := hs b c _ ht hm
  have htime : ∀ j, f.time (p.dir j) = 0 := fun j => h.time (b.good j)
  have htop : p.Top i := top_one (max_eq_right (ht Lim.one).le)
  obtain ⟨e,G,hg⟩ := Pencil.get_frame hf c (fun _ => le_max_left _ _) hc hh
  obtain ⟨d,hd,ha⟩ := Pencil.adapted_exists (p := p) c hf.real htime h.real h.base
    (fun j => h.zero (b.good j))
  obtain ⟨d',hr,he,hf'⟩ := hg.separate hf htime hd
  refine ⟨d',hr,hf',⟨_,b.good i,c.nonzero i,?_⟩,?_,?_,?_⟩
  · have h0 := he.high' (p.dir i)
    rwa [hd.high i htop] at h0
  · intro v
    rw [← he.high v,ha,Pencil.leading_apply (p := p) c]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show p.dir j ∈ {u | P u} from b.good j))
  · intro u hu
    have hz : d.Y u = 0 := hd.detect _ fun j _ => h.orth (b.good j) hu u
    rw [← he.low' u,hz,map_zero]
  · intro v hv hv'
    have h1 := hd.narrow hf.real (b.energy h hf.real ht hm hv hv')
    have h2 : TinyV (d.Y v) := fun j => (h1.small ht j).tiny ht
    simpa only [map_zero,he.low'] using hr.2.eval h2

theorem Tube.separate (hx : Tube f P x q) (hf : f.Rational)
    (h : Directions f P a) (hn : ¬LimV x) (hs : ShortAt x) : ∃ d, Large f P q d := by
  apply hx.by_column hf h hn
  intro b _ T ht hm
  exact ⟨x,b.column h hf.real ht hm hx,hs ht (b.growth h ht hm hx.finite)⟩

omit [Fintype ι] in
theorem Large.zero {v : Space ι} (h : Large f P q d) (hv : StdV v)
    (hh : Lim (f.B q v v)) : d.Y v = 0 :=
  funext fun i => (h.real.2 hv i).near.eq (h.narrow hv.lim hh i)

omit [Fintype ι] in
theorem Large.coercive {v : Space ι} (h : Large f P q d) (hp : f.PSD q) (hv : StdV v)
    (hn : d.Y v ≠ 0) : Huge (f.B q v v) :=
  huge_of_nonneg (hp v) fun hh => hn (h.zero hv hh)

#print axioms Tube.separate
end CubicMin
