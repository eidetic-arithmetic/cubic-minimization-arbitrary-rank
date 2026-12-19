import CubicFrameTest

/-! Combining real frame tests at different points. Finitely many
columns of observations may be specified. A single resulting frame
controls the entire list even if the point depends on precision. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι σ : Type} [Fintype ι] [Fintype σ] {D : FrameBook ι}
  {x : Space ι} {T : ℝ*} {p : Space ι → Space σ} {a : ℕ → Space ι → Space σ}

/-- Evaluations with coefficients represented along the same sequence. -/
def Observes (a : ℕ → Space ι → Space σ) (p : Space ι → Space σ) : Prop :=
  ∀ ⦃u x⦄, TrackV u x → TrackV (fun b => a b (u b)) (p x)

def Powers (r : ℕ) (t : ℝ*) (v : Space σ) : Prop :=
  ∀ i, ∀ m ≤ r, |v i| ^ m ≤ t

theorem early {v : Space σ} {w : ℕ → Space σ} {t : ℕ → ℝ*} (hw : TrackV w v)
    (ht : Track t T) (hv : SlowV T v) (r : ℕ) : ∀ᶠ b in along, Powers r (t b) (w b) := by
  apply eventually_all.mpr
  intro i
  have hm : ∀ᶠ b in along, ∀ m ∈ Finset.range (r+1), |w b i| ^ m ≤ t b :=
    (Finset.range (r+1)).eventually_all.mpr fun m _ => (((hw i).abs.pow m).le ht).mp (hv i m)
  exact hm.mono fun _ he m mle => he m (Finset.mem_range.mpr (Nat.lt_succ_of_le mle))

omit [Fintype σ] in
theorem late {v : Space σ} {w : ℕ → Space σ} {t : ℕ → ℝ*} {r : ℕ → ℕ} (hw : TrackV w v)
    (ht : Track t T) (hr : ∀ m, ∀ᶠ b in along, m ≤ r b)
    (hp : ∀ᶠ b in along, Powers (r b) (t b) (w b)) : SlowV T v := by
  intro i m
  exact (((hw i).abs.pow m).le ht).mpr ((hp.and (hr m)).mono fun _ h => h.1 i m h.2)

namespace FrameBook

def Trial (D : FrameBook ι) (r b : ℕ) (x : Space ι) : Prop :=
  ∃ X, StdV X ∧ D.Bounds r x X ∧ DiscreteAt b X

def Trials (D : FrameBook ι) (good : Space ι → Prop) : Prop :=
  ∀ r, ∃ x v, good x ∧ TrackV v x ∧ ∀ᶠ b in along, D.Trial r b (v b)

variable {good : Space ι → Prop}

theorem Trials.relax (h : D.Trials good) (hT : Huge T) (ho : Observes a p)
    (hc : ∀ ⦃x⦄, good x → LimV (T⁻¹ • x) ∧ SlowV T (p x)) :
    ∃ x, SlowV T (p x) ∧ ShortBasis T x := by
  obtain ⟨t,ht⟩ := track T
  let S := {w : Space ι × Entries ι ι // StdV w.1 ∧ StdV w.2}
  have : Nonempty S := ⟨⟨(0,0),StdV.zero,StdV.zero⟩⟩
  let P := fun b r (w : S) => D.Bounds r w.val.1 w.val.2 ∧ DiscreteAt b w.val.2 ∧
    (D.C r : ℝ*) * gauge w.val.1 ≤ t b ^ 2 ∧ Powers r (t b) (a b w.val.1)
  have he (r) : ∀ᶠ b in along, ∃ w, P b r w := by
    obtain ⟨x,v,hx,hv,ht'⟩ := h r
    obtain ⟨hl,hs⟩ := hc hx
    filter_upwards [ht',D.size_bound hT hl hv ht r,early (ho hv) ht hs r] with b hb h1 h2
    obtain ⟨X,hX,h3,h4⟩ := hb
    exact ⟨⟨(v b,X),hv.std b,hX⟩,h3,h4,h1,h2⟩
  obtain ⟨r,w,hr,hw⟩ := diagonal_select he
  let v := fun b => (w b).val.1
  let X := fun b => (w b).val.2
  obtain ⟨x,hx⟩ := of_std_trackV (u := v) fun b => (w b).property.1
  refine ⟨x,late (ho hx) ht hr (hw.mono fun _ h => h.2.2.2),?_⟩
  exact short_from (D := D) (X := X) hx ht hT hr (fun b => (w b).property.2)
    (hw.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)

end FrameBook
#print axioms FrameBook.Trials.relax
end CubicMin
