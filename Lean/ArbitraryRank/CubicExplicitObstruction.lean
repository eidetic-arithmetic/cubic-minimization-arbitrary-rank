import CubicExplicitIndependent

/-! The two product estimates, applied to the primal and dual limits of real tests, exclude a short nonzero dual row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers Filter Pivot
open Fintype (card)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {D : Dialect} {x : Space ι} {u : ℕ → Space ι}


theorem clear_map {Q : MapV ι κ} (hq : RatMap Q) : ∃ s, 0 < s ∧ Zed s ∧ ZMap (s • Q) := by
  have hr : RatV (fun ij : κ × ι => Q (unitV ij.2) ij.1) :=
    fun ij => hq (unitV_zed ij.2).rat ij.1
  obtain ⟨s,hs,hz,hh⟩ := hr.clear
  have hi (i : κ) : IntL (s • (coord i).comp Q) := fun j => hh (i,j)
  exact ⟨s,hs,hz,fun _ hv i => (hi i).eval hv⟩

theorem Passes.projected (h : Passes D x) (hd : Huge (gauge x))
    {Q : MapV ι κ} (hq : RatMap Q) (hg : Generic (Q x))
    {P : MapV κ τ} (hp : AlgMap P) (hi : Function.Bijective P) :
    ¬Small (gauge x) (∏ i, P (Q x) i) := by
  obtain ⟨s,hs,hz,hh⟩ := clear_map hq
  have he : Generic (s • Q x) := by
    intro f hf hv
    rw [map_smul,smul_eq_mul] at hv
    exact hg hf ((mul_eq_zero.mp hv).resolve_left hs.ne')
  have hm := Moderate.map hd (Moderate.id x) hq.std
  have h' : ModerateV (gauge x) (s • Q x) := fun i =>
    (Moderate.lim hd hz.std.lim).mul (hm i)
  intro hu
  apply h.rigid hh he hp hi hd h'
  simp only [LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  exact (hd.slow (hz.std.lim.pow _)).mul_small hu

theorem no_dual {l : τ → Form ι} {a : Space τ} {y : Form ι}
    (hg : Generic x) (hd : Huge (gauge x)) (hx : Passes D x)
    (hy : Passes D (Pivot.entries y)) (h : Reading x y l a) : y = 0 := by
  obtain ⟨J,_,k,b,hk⟩ := reduce h
  cases isEmpty_or_nonempty J with
  | inl => rw [← hk.eq,Finset.sum_of_isEmpty]
  | inr =>
    obtain ⟨K,_,Q,E,c⟩ := coordinates y
    refine hk.vanish_with hd c (dual_free hy c)
      (fun {_} hp he => hx.projected hd c.proj (c.generic hg) hp he) ?_
    intro P hp he hm
    have hu := generic_of_independent c.dual
    rw [← adj_eq] at hu hm ⊢
    exact hy.rigid (adj_zed c.lift) hu hp he hd hm

#print axioms no_dual
end CubicMin.Explicit
