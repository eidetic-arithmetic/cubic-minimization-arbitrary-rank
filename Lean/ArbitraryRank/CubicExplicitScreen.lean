import CubicExplicitSieve
import CubicRealReadings

/-! Finite tests on arbitrary real points. Every test holds on the integer lattice. The separate budget for the algebraic certificate stays fixed when a test is carried to the limit. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


def LevelsAt (N : ℕ) (x : Space ι) :=
  ∀ a : Space ι, ZedV a → Box N a → |a ⬝ᵥ x| ≤ (N:ℝ*) → Zed (a ⬝ᵥ x)

def Inspection (D : Dialect) (N : ℕ) {m : ℕ} (z : Space (Fin m)) :=
  ∀ a ≤ N, ∀ b ≤ N, ∀ B ≤ N, ∀ n ≤ N,
    Twin (array D m m a) (array D m m b) →
    certifiedArray (joined (array D m m a) (array D m m b)) B →
    Sieve B n (array D m m a) z

def Screen (D : Dialect) (N : ℕ) (x : Space ι) :=
  LevelsAt N x ∧ ∀ m ≤ N, 2 ≤ m → ∀ U : Entries ι (Fin m), ZedV U → Box N U →
    Inspection D N (lin U x)

theorem dot_eq (a x : Space ι) : dot a x = a ⬝ᵥ x := dot_apply _ _

theorem screen_int (A : EffectiveSubspace.Statement) (D : Dialect) (N : ℕ)
    (hx : ZedV x) : Screen D N x := by
  constructor
  · intro a ha _ _
    rw [← dot_eq]
    exact (dot_integral ha).eval hx
  intro m _ hm U hU _ a _ b _ B _ n _ ht hc
  have hz : ZedV (lin U x) := by
    intro i
    rw [lin_apply]
    exact Zed.sum fun j _ => (hx j).mul (hU _)
  exact sieve A ((Fintype.card_fin _).symm ▸ hm) (fun _ _ => D.alg _) (fun _ _ => D.alg _) ht hc hz n

def Passes (D : Dialect) (x : Space ι) :=
  ∃ u : ℕ → Space ι, TrackV u x ∧ ∀ᶠ N in along, Screen D N (u N)

theorem Passes.discrete (h : Passes D x) {l : Form ι} (hl : IntL l)
    (hb : Lim (l x)) : Zed (l x) := by
  obtain ⟨v,hv,hs⟩ := h
  have ht := hl.rat.std.onTrack hv
  have he (y : Space ι) : Pivot.entries l ⬝ᵥ y = l y := by
    rw [Form.expand]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hz : ZedV (Pivot.entries l) := hl
  have ha : ∀ᶠ N in along, Zed (l (v N)) := by
    filter_upwards [hs,hz.std.box,ht.bound hb] with N hN hN' hN''
    exact (he _ : _ = l (v N)) ▸ hN.1 _ hz hN' (by rw [he];exact hN'')
  obtain ⟨_,hh,eq⟩ := (ha.and (ht.attains hb ha)).exists
  rwa [← eq]

theorem Passes.huge [Nontrivial ι] (h : Passes D x) (hg : Generic x) : Huge (gauge x) := by
  refine huge_of_nonneg (zero_le_one.trans (le_gauge x)) fun he => ?_
  have hz : ZedV x := fun i => h.discrete (l := coord i) (fun j => unitV_zed j i)
    (he.of_abs_le (gauge_bound x i))
  exact (generic_large hg (fun i => (hz i).hint) he).false

#print axioms screen_int
#print axioms Passes.huge
end CubicMin.Explicit
