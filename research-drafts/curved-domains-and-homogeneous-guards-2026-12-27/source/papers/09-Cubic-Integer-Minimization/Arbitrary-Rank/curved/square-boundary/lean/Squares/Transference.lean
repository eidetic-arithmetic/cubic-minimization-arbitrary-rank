import Squares.Prune

/-!
Minimizing over finitely many translated sublattices. Repetitions are
allowed. The covering hypothesis concerns attained costs, so it survives
the removal of directions irrelevant to the objective.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

variable {I K R : Type} [Fintype K] [Fintype I]

def CostCover (H : Matrix K K ℤ[X]) (b : K → ℤ[X]) (d : ℤ)
    (r : R → K → ℤ) (v : I → K → ℤ[X]) :=
  ∀ x z, ∃ a y, cost H b d x z = cost H b d x (atGrid (r a) v x y)

variable [Fintype R] [Nonempty R] {H : Matrix K K ℤ[X]} {b : K → ℤ[X]} {d : ℤ}
  {r : R → K → ℤ} {v : I → K → ℤ[X]}

theorem CostCover.transfer (h : CostCover H b d r v) (hs : ∀ i j, H i j = H j i)
    (hd : 0 < d)
    (small : ∀ a, CandidateList (gram H v) (translated H b d (r a) v) d) :
    CandidateList H b d := by
  classical
  choose S hS hw using small
  let T := fun a => Formula.lift (r a) v '' S a
  refine ⟨⋃ a, T a, finite_iUnion (fun a => (hS a).image _),?_⟩
  have all := eventually_all.mpr hw
  filter_upwards [all] with x hx
  choose y hy hf using hx
  let z := fun a => atGrid (r a) v x (y a)
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image (fun a => cost H b d x (z a))
    Finset.univ_nonempty
  obtain ⟨F,hF,hfit⟩ := hf a
  refine ⟨z a, (optimal_iff H b hd x (z a)).mpr ?_,Formula.lift (r a) v F,
    mem_iUnion.mpr ⟨a,⟨F,hF,rfl⟩⟩, hfit.lift (r a) v⟩
  intro w
  obtain ⟨j,u,hu⟩ := h x w
  refine (ha j (Finset.mem_univ _)).trans ?_
  unfold z
  rw [hu,grid_cost hs,grid_cost hs]
  exact add_le_add_right ((optimal_iff _ _ hd _ _).mp (hy j) u) _

omit [Fintype R] [Nonempty R] in
theorem CostCover.prune (h : CostCover H b d r v) (hs : ∀ i j, H i j = H j i)
    (hp : PositiveTail H) (hn : NoDrift H b)
    (p : I → Prop) [DecidablePred p] (h0 : ∀ i, ¬p i → pair H (v i) (v i) = 0) :
    CostCover H b d r (fun i : Subtype p => v i) := by
  intro x z
  obtain ⟨a,y,hy⟩ := h x z
  exact ⟨a,_,hy.trans (grid_prune hs hp hn v p h0 d x (r a) y)⟩

abbrev Residue (K : Type) (n : ℤ) := K → ↥(Icc (0 : ℤ) |n|)

def asVector {n : ℤ} (a : Residue K n) : K → ℤ := fun k => a k

theorem Covers.cost_cover {n : ℤ} (h : Covers n v) (hn : n ≠ 0) :
    CostCover H b d (asVector (n := n)) v := by
  intro x z
  obtain ⟨r,y,hr,hy⟩ := h.residues hn x z
  let a : Residue K n := fun k => ⟨r k,(hr k).1,(hr k).2.le⟩
  exact ⟨a,y,congrArg (cost H b d x) (funext hy)⟩

theorem reduced_candidates (hs : ∀ i j, H i j = H j i)
    (hp : PositiveTail H) (hd : 0 < d)
    (h : CostCover H b d r v) (hr : hp.family.size.Reduced v)
    (ha : ∀ i, gram H v i i ≠ 0) : CandidateList H b d := by
  apply h.transfer hs hd
  intro a
  let l := translated H b d (r a) v
  have act : Active (gram H v) := ⟨gram_rule hp hr,ha⟩
  obtain ⟨S,hS,hc⟩ := vector_list hs hp v hr ha l hd
  refine ⟨S,hS,?_⟩
  filter_upwards [hc,act.attains (gram_symmetric hs v) (hp.transform v) l hd] with x hx hx'
  obtain ⟨z,hz⟩ := hx'
  exact ⟨z,hz,hx z hz⟩

/-- No rank or nonsingularity hypothesis on the polynomial Hessian. -/
theorem semidefinite (hs : ∀ i j, H i j = H j i) (hp : PositiveTail H)
    (hn : NoDrift H b) (hd : 0 < d) : Progressions H b d := by
  classical
  obtain ⟨v,⟨n,hn',cov⟩,hr,_⟩ := hp.family.size.exists_reduced _ (axes_full (I := K))
  let p i := pair H (v i) (v i) ≠ 0
  have ne : Nonempty (Residue K n) := ⟨fun _ => ⟨0,le_rfl,abs_nonneg _⟩⟩
  have h := (cov.cost_cover (H := H) (b := b) (d := d) hn').prune hs hp hn p
    (fun i ni => not_ne_iff.mp ni)
  exact (reduced_candidates hs hp hd h (hr.principal p) (fun i => i.property)).select hd

end Squares.One
