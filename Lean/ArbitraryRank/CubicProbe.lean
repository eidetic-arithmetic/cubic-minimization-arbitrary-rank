import CubicStage

/-! Finite ring tests on a real matrix. A genuine integral matrix passes
each test. On any sequence passing to increasing depth, the entries
generate a rational coefficient ring with no nonzero infinitesimals.
The sequence itself need not consist of integral matrices. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} {v : Space ι} {x y : ℝ*} {f g : ℕ → ℝ*}

theorem eventually_nat (r : ℕ) : ∀ᶠ b in along, r ≤ b := by
  simpa using (Std.nat r).track.bound (Std.nat r).lim

/-- Initial leaves are the matrix entries and the integers in a finite box.
There are only three binary gates. -/
def Batch (v : Space ι) (b : ℕ) : ℕ → ℝ* → Prop
  | 0, x => (∃ i, x = v i) ∨ (Zed x ∧ |x| ≤ (b : ℝ*))
  | m+1, x => Batch v b m x ∨ ∃ a c, Batch v b m a ∧ Batch v b m c ∧
    (x = a+c ∨ x = a-c ∨ x = a*c)

def DiscreteAt (b : ℕ) (v : Space ι) : Prop :=
  ∀ ⦃x⦄, Batch v b b x → |x| < 1 → x = 0

variable {m n b : ℕ}

theorem Batch.mono (hx : Batch v b m x) (h : m ≤ n) : Batch v b n x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

theorem Batch.zed (hv : ZedV v) (hx : Batch v b m x) : Zed x := by
  induction m generalizing x with
  | zero =>
    rcases hx with (⟨i,rfl⟩|⟨hz,-⟩)
    · exact hv i
    · exact hz
  | succ m ih =>
    rcases hx with h|⟨a,c,ha,hc,rfl|rfl|rfl⟩
    · exact ih h
    · exact (ih ha).add (ih hc)
    · exact (ih ha).sub (ih hc)
    · exact (ih ha).mul (ih hc)

theorem ZedV.discreteAt (hv : ZedV v) (b : ℕ) : DiscreteAt b v :=
  fun _ hx => (Batch.zed hv hx).hint.small

namespace Probe
variable {X : ℕ → Space ι}

def Stable (X : ℕ → Space ι) (x : ℝ*) : Prop :=
  ∃ m f, Track f x ∧ ∀ᶠ b in along, Batch (X b) b m (f b)

theorem Stable.zed (hx : Zed x) : Stable X x :=
  ⟨0,_,hx.std.track,(hx.std.track.bound hx.std.lim).mono fun _ h => Or.inr ⟨hx,h⟩⟩

theorem Stable.entry (h : TrackV X v) (i) : Stable X (v i) :=
  ⟨0,_,h i,Eventually.of_forall fun _ => Or.inl ⟨i,rfl⟩⟩

theorem Stable.pair (hx : Stable X x) (hy : Stable X y) :
    Stable X (x+y) ∧ Stable X (x-y) ∧ Stable X (x*y) := by
  obtain ⟨m,f,hf,hf'⟩ := hx
  obtain ⟨n,g,hg,hg'⟩ := hy
  let k := max m n
  have he : ∀ᶠ b in along, Batch (X b) b k (f b) ∧ Batch (X b) b k (g b) :=
    (hf'.and hg').mono fun _ h => ⟨h.1.mono (le_max_left ..),h.2.mono (le_max_right ..)⟩
  exact ⟨⟨k+1,_,hf.add hg,he.mono fun _ h => Or.inr ⟨_,_,h.1,h.2,Or.inl rfl⟩⟩,
    ⟨k+1,_,hf.sub hg,he.mono fun _ h => Or.inr ⟨_,_,h.1,h.2,Or.inr (Or.inl rfl)⟩⟩,
    ⟨k+1,_,hf.mul hg,he.mono fun _ h => Or.inr ⟨_,_,h.1,h.2,Or.inr (Or.inr rfl)⟩⟩⟩

theorem Stable.mul (hx : Stable X x) (hy : Stable X y) : Stable X (x*y) := (hx.pair hy).2.2

theorem Stable.separate (hx : Stable X x) (h : ∀ᶠ b in along, DiscreteAt b (X b))
    (ht : Tiny x) : x = 0 := by
  obtain ⟨m,f,hf,hf'⟩ := hx
  have h1 := (Std.one.neg.track.lt hf).mp (Std.one.neg.near.lt ht (by norm_num))
  have h2 := (hf.lt Std.one.track).mp (ht.lt Std.one.near zero_lt_one)
  apply hf.zero.mpr
  filter_upwards [h,eventually_nat m,hf',h1,h2] with b hb hm he hl hr
  exact hb (he.mono hm) (abs_lt.mpr ⟨hl,hr⟩)

def grid (X : ℕ → Space ι) (h : ∀ᶠ b in along, DiscreteAt b (X b)) : Grid where
  mem := fun x => ∃ a, Zed a ∧ a ≠ 0 ∧ Stable X (a*x)
  rational x hx := by
    obtain ⟨q,rfl⟩ := hx
    have ht : (q.den : ℝ*) * (q : ℝ*) = (q.num : ℝ*) := by
      simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using
        congrArg (fun q : ℚ => (q : ℝ*)) q.den_mul_eq_num
    exact ⟨q.den,⟨q.den,by simp⟩,Nat.cast_ne_zero.mpr q.den_ne_zero,
      by rw [ht];exact Stable.zed ⟨_,rfl⟩⟩
  add x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert (((Stable.zed hm).mul ha).pair ((Stable.zed hn).mul hb)).1 using 1;ring
  sub x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert (((Stable.zed hm).mul ha).pair ((Stable.zed hn).mul hb)).2.1 using 1;ring
  mul x y hx hy := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    obtain ⟨m,hm,hm',hb⟩ := hy
    refine ⟨_,hn.mul hm,mul_ne_zero hn' hm',?_⟩
    convert ha.mul hb using 1;ring
  separate x hx ht := by
    obtain ⟨n,hn,hn',ha⟩ := hx
    exact (mul_eq_zero.mp (ha.separate h (Near.mul_zero hn.std.lim ht))).resolve_left hn'

theorem grid_on (h : ∀ᶠ b in along, DiscreteAt b (X b)) (ht : TrackV X v) :
    (grid X h).On v := by
  intro i
  exact ⟨1,Zed.one,one_ne_zero,by rw [one_mul];exact Stable.entry ht i⟩

end Probe
#print axioms Probe.grid_on
end CubicMin
