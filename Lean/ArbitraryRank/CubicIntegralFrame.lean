import CubicGap

/-! The only arithmetic requirements for separation are a frame of
controlled columns and discreteness after clearing fixed denominators. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin

variable {ι σ κ : Type} {T : ℝ*} {f : Marked ι} {p : Pencil f σ T} {d : Split ι}
namespace Grid

def Fraction (x : ℝ*) : Prop := ∃ n, Zed n ∧ n ≠ 0 ∧ HInt (n*x)

/-- Actual integer coordinates supply the separation property. -/
def arithmetic : Grid where
  mem := Fraction
  rational x hx := by
    obtain ⟨q,rfl⟩ := hx
    have ht : (q.den : ℝ*) * (q : ℝ*) = (q.num : ℝ*) := by
      simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using
        congrArg (fun q : ℚ => (q : ℝ*)) q.den_mul_eq_num
    exact ⟨q.den,⟨q.den,by simp⟩,Nat.cast_ne_zero.mpr q.den_ne_zero,
      by rw [ht]; exact Zed.hint ⟨_,rfl⟩⟩
  add x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert (hm.hint.mul ha).add (hn.hint.mul hb) using 1;ring
  sub x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert (hm.hint.mul ha).sub (hn.hint.mul hb) using 1;ring
  mul x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert ha.mul hb using 1;ring
  separate x hx ht := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    have h := Near.mul_zero hn.std.lim ht
    have he := ha.small (abs_lt.mpr ⟨Std.one.neg.near.lt h (by norm_num),h.lt Std.one.near zero_lt_one⟩)
    exact (mul_eq_zero.mp he).resolve_left hn'

def On (G : Grid) (x : Space ι) : Prop := ∀ i, G.mem (x i)

theorem on_int {x : Space ι} (hx : HIntV x) : arithmetic.On x :=
  fun i => ⟨1,Zed.one,one_ne_zero,by rw [one_mul];exact hx i⟩

variable {G : Grid} {x y z : Space ι} [Fintype ι]

theorem On.form (hx : G.On x) {l : Form ι} (hl : RatL l) : G.mem (l x) := by
  rw [Form.expand]
  exact G.sum fun i _ => G.mul (hx i) (G.rational (hl i))

theorem On.tri (hx : G.On x) (hy : G.On y) (hz : G.On z) {B : Trilin ι}
    (hb : ∀ i j k, RatVal (B (unitV i) (unitV j) (unitV k))) :
    G.mem (B x y z) := by
  rw [Trilin.expand]
  exact G.sum fun k _ => G.sum fun j _ => G.sum fun i _ =>
    G.mul (hz k) (G.mul (hy j) (G.mul (hx i) (G.rational (hb i j k))))

end Grid

variable [Fintype ι] [Fintype σ] [Fintype κ]

def Marked.Rational (f : Marked ι) : Prop :=
  RatL f.time ∧ ∀ i j k, RatVal (f.B (unitV i) (unitV j) (unitV k))

theorem Marked.Rational.real (hf : f.Rational) : f.Real := by
  refine ⟨hf.1.std,?_⟩
  intro x y z hx hy hz
  rw [Trilin.expand]
  exact Std.sum fun k _ => Std.sum fun j _ => Std.sum fun i _ =>
    (hz k).mul ((hy j).mul ((hx i).mul (hf.2 i j k).std))

theorem Pencil.time (p : Pencil f σ T) (hf : f.Real)
    (ht : ∀ i, f.time (p.dir i) = 0) {x : Space ι} (hx : p.Column x) : Slow T (f.time x) := by
  obtain ⟨a,e,rfl,-,he⟩ := hx
  simpa only [map_add,long,map_sum,map_smul,ht,smul_zero,Finset.sum_const_zero,zero_add]
    using hf.1.slow p.height he.1

structure Pencil.Frame (p : Pencil f σ T) (e : IsoV κ ι) (G : Grid) : Prop where
  control : ∀ j, p.Column (e (unitV j))
  grid : ∀ j, G.On (e (unitV j))

theorem Pencil.Frame.separate {e : IsoV κ ι} {G : Grid}
    (h : p.Frame e G) (hf : f.Rational) (ht : ∀ i, f.time (p.dir i) = 0)
    (hd : p.Adapted d) :
    ∃ d' : Split ι, d'.Real ∧ Marked.Alignment d d' ∧ f.Separated d' := by
  apply Marked.frame_separates (G := G) hf.real hd.real hd.admissible e p.height
  constructor
  · intro j
    refine ⟨(h.grid j).form hf.1,p.time hf.real ht (h.control j),?_⟩
    change Small T (f.time (e (unitV j)) - f.time (e (unitV j)))
    rw [sub_self]; exact Small.zero
  · intro i j k
    rw [Marked.pull_B,Marked.pull_B]
    exact ⟨(h.grid i).tri (h.grid j) (h.grid k) hf.2,
      (h.control i).slow hf.real (h.control j) (h.control k),
      hd.error hf.real (h.control i) (h.control j) (h.control k)⟩

#print axioms Pencil.Frame.separate
end CubicMin
