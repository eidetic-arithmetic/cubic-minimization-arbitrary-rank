import CubicExplicitObstruction

/-! A terminating search using real quantifier elimination. The finite tests apply to both the input vector and the assembled dual row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}
open Pivot.ScaleRows
variable {l : τ → Form ι} {m N : ℕ}


def weighted (l : τ → Form ι) (a : Space τ) := ∑ i, a i • l i

def Checks (l : τ → Form ι) (x : Space ι) := ∀ i, l i x = 0 → l i = 0

def Cheap (l : τ → Form ι) (x : Space ι) (a : Space τ) (m : ℕ) :=
  ∀ i, |a i * l i x|^m * gauge x ≤ (C τ)^m

def Guard (D : Dialect) (l : τ → Form ι) (m N : ℕ) (x : Space ι) :=
  ∀ a : Space τ, StdV a → Cheap l x a m → Screen D N (Pivot.entries (weighted l a)) →
    Pivot.entries (weighted l a) = 0

def Trial (D : Dialect) (l : τ → Form ι) (m N : ℕ) :=
  ∀ x : Space ι, StdV x → FreeOf N x → Screen D N x → Checks l x ∧ Guard D l m N x

theorem track_weight (hl : ∀ i, AlgL (l i)) {v : ℕ → Space τ} {a : Space τ} (hv : TrackV v a) :
    TrackV (fun N => Pivot.entries (weighted l (v N))) (Pivot.entries (weighted l a)) := by
  intro j
  simp only [Pivot.entries,weighted,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Track.sum (u := fun n i => v n i * l i (unitV j)) fun i _ =>
    (hv i).mul ((hl i).std (unitV_std j)).track

theorem eventually_checks (hl : ∀ i, AlgL (l i)) (hg : Generic x) (hx : Passes D x)
    (hu : TrackV u x) : ∀ᶠ N in along, Checks l (u N) := by
  apply eventually_all.mpr
  intro i
  by_cases h : l i = 0
  · exact Eventually.of_forall fun _ _ => h
  have he : ∀ᶠ N in along, l i (u N) ≠ 0 := Ultrafilter.eventually_not.mpr fun ht =>
    h (hx.independent ZMap.id hg (hl i) (((hl i).std.onTrack hu).zero.mpr ht))
  exact he.mono fun _ hn h₀ => (hn h₀).elim

theorem eventually_guard (hl : ∀ i, AlgL (l i)) (hg : Generic x) (hx : Passes D x)
    (hd : Huge (gauge x)) (hu : TrackV u x) (m : ℕ) :
    ∀ᶠ N in along, Guard D l m N (u N) := by
  by_contra hn
  have bad := Ultrafilter.eventually_not.mpr hn
  let p (n) (a : Space τ) := Cheap l (u n) a m ∧
    Screen D n (Pivot.entries (weighted l a)) ∧ Pivot.entries (weighted l a) ≠ 0
  have ex (n) : ∃ a, StdV a ∧ (¬Guard D l m n (u n) → p n a) := by
    by_cases h : Guard D l m n (u n)
    · exact ⟨0,StdV.zero,fun hn' => (hn' h).elim⟩
    unfold Guard at h
    push Not at h
    obtain ⟨a,ha,h₁,h₂,h₃⟩ := h
    exact ⟨a,ha,fun _ => ⟨h₁,h₂,h₃⟩⟩
  choose v hv hv' using ex
  obtain ⟨a,ha⟩ := of_std_trackV hv
  have hp := bad.mono fun n h => hv' n h
  have ht := track_weight hl ha
  have hy : Passes D (Pivot.entries (weighted l a)) := ⟨_,ht,hp.mono fun _ h => h.2.1⟩
  have he : weighted l a = 0 := by
    refine no_dual hg hd hx hy (l := l) (a := a) ⟨hl,fun i => ?_,rfl⟩
    apply power_small (m := m) hd ((c_std τ).lim.pow m)
    apply (((((ha i).mul ((hl i).std.onTrack hu)).abs.pow m).mul hu.gauge).le
      ((c_std τ).track.pow m)).mpr
    exact hp.mono fun _ h => h.1 i
  have hz := (ht.eq StdV.zero.track).mp (by rw [he];rfl)
  obtain ⟨_,h₁,h₂⟩ := (hp.and hz).exists
  exact h₁.2.2 h₂

theorem trial_exists [Nontrivial ι] (D : Dialect) (hl : ∀ i, AlgL (l i)) (m : ℕ) :
    ∃ N, Trial D l m N := by
  by_contra! hn
  unfold Trial at hn
  push Not at hn
  choose v hv hf hs hbad using hn
  obtain ⟨y,hy⟩ := of_std_trackV hv
  have hg := generic_limit hy (Eventually.of_forall hf)
  have hx : Passes D y := ⟨v,hy,Eventually.of_forall hs⟩
  obtain ⟨n,h₁,h₂⟩ := ((eventually_checks hl hg hx hy).and
    (eventually_guard hl hg hx (hx.huge hg) hy m)).exists
  exact hbad n h₁ h₂

#print axioms trial_exists
end CubicMin.Explicit
