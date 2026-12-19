import CubicDiagonalTest

/-! Finite outer tests for the short logarithmic tangent input.
The arithmetic implication has only integral arguments. At real arguments
the frame is quantified over the reals with bounded ring tests. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} [Fintype ι] {u : ℕ → Space ι} {x : Space ι} {T : ℝ*}

/-- A list of real algebraic rows, their subpower constants, and the
exceptional rational hyperplanes at each precision. Affine rows use
a leading coordinate equal to one. -/
structure FrameBook (ι : Type) [Fintype ι] where
  row : ℕ → Form ι
  alg : ∀ i, AlgL (row i)
  exhaustive : ∀ ⦃l⦄, AlgL l → ∃ i, row i = l
  avoid : ℕ → Finset (Form ι)
  proper : ∀ r, ∀ l ∈ avoid r, RatL l ∧ l ≠ 0
  C : ℕ → ℕ

namespace FrameBook
variable (D : FrameBook ι) {r b : ℕ}

def Clear (r : ℕ) (x : Space ι) : Prop := ∀ l ∈ D.avoid r, l x ≠ 0

def Bounds (r : ℕ) (x : Space ι) (X : Entries ι ι) : Prop :=
  Function.Injective (lin X) ∧
  ∀ i ≤ r, ∀ j, let a := D.row i x
                let b := D.row i (lin X (unitV j))
                b = a * (b/a) ∧ ∀ m ≤ r, (|b/a| ^ m)^2 ≤ (D.C r : ℝ*) * gauge x

/-- The external number theoretic input. Only integral points are tested.
Exponent 1/(2r) suffices for each positive r, increasing the constant
and adjoining the point itself to the independent spatial columns. -/
def Lattice (domain : Space ι → Prop) : Prop :=
  ∀ r, ∀ ⦃x⦄, domain x → ZedV x → D.Clear r x →
    ∃ X, ZedV X ∧ D.Bounds r x X

/-- The outer filter uses a real matrix and finitely many polynomial gaps.
Each of the first b precisions has its own exceptional list. -/
def Pass (b : ℕ) (x : Space ι) : Prop :=
  ∀ r ≤ b, D.Clear r x → ∃ X, StdV X ∧ D.Bounds r x X ∧ DiscreteAt b X

variable {D}

theorem Lattice.pass {domain} (h : D.Lattice domain) (hd : domain x) (hx : ZedV x) (b : ℕ) :
    D.Pass b x := by
  intro r _ he
  obtain ⟨X,hX,hX'⟩ := h r hd hx he
  exact ⟨X,hX.std,hX',hX.discreteAt b⟩

theorem clear (D : FrameBook ι) (hg : Generic x) (hu : TrackV u x) (r : ℕ) :
    ∀ᶠ b in along, D.Clear r (u b) := by
  apply (D.avoid r).eventually_all.mpr
  intro l hl
  obtain ⟨hr,hn⟩ := D.proper r l hl
  apply Ultrafilter.eventually_not.mpr
  intro he
  exact hn (LinearMap.ext (hg hr ((hr.std.onTrack hu).zero.mpr he)))

theorem size_bound (D : FrameBook ι) (hT : Huge T) (hx : LimV (T⁻¹ • x))
    (hu : TrackV u x) {t : ℕ → ℝ*} (ht : Track t T) (r : ℕ) :
    ∀ᶠ b in along, (D.C r : ℝ*) * gauge (u b) ≤ t b ^ 2 := by
  apply (((Std.nat _).track.mul hu.gauge).le (ht.pow 2)).mp
  have h := (hT (((Std.nat (D.C r)).lim).mul (hx.gauge hT))).le
  have hu' := mul_le_mul_of_nonneg_left h hT.pos.le
  rwa [← mul_assoc T, mul_comm T, mul_assoc, ← mul_assoc T, mul_inv_cancel₀ hT.pos.ne',
    one_mul, ← sq] at hu'

/-- The precision and the matrix are chosen together, with the same
matrix eventually meeting every fixed order of the inequalities. -/
theorem choose_frame (hg : Generic x) (hu : TrackV u x) (h : ∀ᶠ b in along, D.Pass b (u b))
    (hT : Huge T) (hx : LimV (T⁻¹ • x)) {t : ℕ → ℝ*} (ht : Track t T) :
    ∃ (r : ℕ → ℕ) (X : ℕ → Entries ι ι), (∀ m, ∀ᶠ b in along, m ≤ r b) ∧
      (∀ b, StdV (X b)) ∧ ∀ᶠ b in along, D.Bounds (r b) (u b) (X b) ∧ DiscreteAt b (X b) ∧
        (D.C (r b) : ℝ*) * gauge (u b) ≤ t b ^ 2 := by
  let S := {A : Entries ι ι // StdV A}
  have : Nonempty S := ⟨⟨0,fun _ => Std.zero⟩⟩
  let P := fun b r (A : S) => D.Bounds r (u b) A.val ∧ DiscreteAt b A.val ∧
    (D.C r : ℝ*) * gauge (u b) ≤ t b ^ 2
  have he (r) : ∀ᶠ b in along, ∃ A, P b r A := by
    filter_upwards [h,eventually_nat r,D.clear hg hu r,D.size_bound hT hx hu ht r]
      with b hb hr hc ht'
    obtain ⟨X,hX,h1,h2⟩ := hb r hr hc
    exact ⟨⟨X,hX⟩,h1,h2,ht'⟩
  obtain ⟨r,X,hr,hX⟩ := diagonal_select he
  exact ⟨r,fun b => (X b).val,hr,fun b => (X b).property,hX⟩

theorem short_from (hu : TrackV u x) {t : ℕ → ℝ*} (ht : Track t T) (hT : Huge T)
    {r : ℕ → ℕ} {X : ℕ → Entries ι ι} (hr : ∀ m, ∀ᶠ b in along, m ≤ r b)
    (hstd : ∀ b, StdV (X b))
    (he : ∀ᶠ b in along, D.Bounds (r b) (u b) (X b) ∧ DiscreteAt b (X b) ∧
      (D.C (r b) : ℝ*) * gauge (u b) ≤ t b ^ 2) : ShortBasis T x := by
  intro τ _ l hl
  obtain ⟨A,hA⟩ := of_std_trackV hstd
  have hi := hA.injective (he.mono fun _ hb => hb.1.1)
  have hd := he.mono fun _ hb => hb.2.1
  have hgrid := Probe.grid_on hd hA
  refine ⟨LinearEquiv.ofInjectiveEndo (lin A) hi,Probe.grid X hd,?_,?_⟩
  · intro j i
    change (Probe.grid X hd).mem (lin A (unitV j) i)
    rw [lin_unit]
    exact hgrid (i,j)
  intro k j
  obtain ⟨i,hi'⟩ := D.exhaustive (hl k)
  rw [← hi']
  have ha := (D.alg i).std.onTrack hu
  have hb := (D.alg i).std.onTrack (hA.col j)
  have hq := hb.div ha
  change Short T _ (D.row i (lin A (unitV j)))
  refine ⟨_,?_,(hb.eq (ha.mul hq)).mpr ?_⟩
  · intro m
    apply ((hq.abs.pow m).le ht).mpr
    filter_upwards [he,hr i,hr m,ht.pos.mp hT.pos] with b he' hi' hm hp
    exact (sq_le_sq₀ (pow_nonneg (abs_nonneg _) m) hp.le).mp
      (((he'.1.2 i hi' j).2 m hm).trans he'.2.2)
  · filter_upwards [he,hr i] with b he' hi'
    exact (he'.1.2 i hi' j).1

theorem short (hg : Generic x) (hu : TrackV u x) (h : ∀ᶠ b in along, D.Pass b (u b)) :
    ShortAt x := by
  intro T hT hx
  obtain ⟨t,ht⟩ := track T
  obtain ⟨r,X,hr,hstd,he⟩ := choose_frame hg hu h hT hx ht
  exact short_from hu ht hT hr hstd he

end FrameBook
#print axioms FrameBook.short
end CubicMin
