import CubicExplicitFree

/-! For a generic integral projection of a limit, every fixed algebraic product test survives. Its exceptional box is independent of the running search index. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem tracked_product {P : ι → Space ι} (hp : ∀ i j, Alg (P i j)) (hu : TrackV u x) :
    Track (fun N => product P (u N)) (product P x) := by
  exact track_prod (s := Finset.univ) (u := fun n i => P i ⬝ᵥ u n) (v := fun i => P i ⬝ᵥ x)
    (fun i => Track.sum (u := fun n j => P i j * u n j) fun j _ =>
      (hp i j).std.track.mul (hu j))

theorem Passes.inspect (h : Passes D x) {m : ℕ} (hm : 2 ≤ m) {U : MapV ι (Fin m)}
    (hi : ZMap U) (hg : Generic (U x)) {P Q : Fin m → Space (Fin m)}
    (hp : ∀ i j, Alg (P i j)) (hq : ∀ i j, Alg (Q i j)) (ht : Twin P Q) (n : ℕ) :
    1 < |product P (U x)|^(n+1) * gauge (U x) := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,hv,hs⟩ := h
  obtain ⟨a,ha⟩ := array_all D hp
  obtain ⟨b,hb⟩ := array_all D hq
  have halg : ∀ i j, Alg (joined P Q i j) := by
    rintro (i|i) j
    · exact hp i j
    exact hq i j
  obtain ⟨B,hB⟩ := certified_eventually halg
  have hz : ZedV (mat U) := fun ij => hi (unitV_zed ij.2) ij.1
  have hU := hi.rat.std.onTrack hv
  have hc := generic_free hg hU (archLimit (cap B) (card (Fin m)) n)
  apply (Std.one.track.lt ((((tracked_product hp hU).abs.pow (n+1)).mul hU.gauge))).mpr
  filter_upwards [hs,hc,generic_nonzero hg hU,hz.std.box,eventually_nat m,eventually_nat a,
    eventually_nat b,eventually_nat B,eventually_nat n] with N hN hN' hn hbox hm' ha' hb' hB' hn'
  have he := hN.2 m hm' hm (mat U) hz hbox a ha' b hb' B hB' n hn'
  rw [lin_mat,ha,hb] at he
  exact he ht (hB B le_rfl) hN' hn

#print axioms Passes.inspect
end CubicMin.Explicit
