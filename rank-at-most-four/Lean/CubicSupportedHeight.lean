import CubicPolarChart

namespace CubicSupportedHeight
open CubicDeformedBox CubicMomentRows CubicPolarChart CubicComponentHeight CubicIntegerJets CubicPolyhedra CubicSingularJoins Metric
open scoped BigOperators Topology
variable {n : ℕ}

def ds (j i : Fin n) : Slot (n+n) := if i=j then .one else .var (Fin.castAdd n i)
def us (z k i : Fin n) : Slot (n+n) := if i=z then .zero else if i=k then .one else .var (Fin.natAdd n i)

private theorem join_box (d u : V n) (D : d∈box n) (U : u∈box n) : Fin.append d u∈box (n+n) := by
  constructor
  · intro i
    exact Fin.addCases (motive:=fun j => (0:ℝ)≤Fin.append d u j)
      (fun j => (D.1 j : (0:ℝ)≤d j).trans_eq (Fin.append_left d u j).symm) (fun j => (U.1 j : (0:ℝ)≤u j).trans_eq (Fin.append_right d u j).symm) i
  · intro i
    exact Fin.addCases (motive:=fun j => Fin.append d u j≤(1:ℝ))
      (fun j => (Fin.append_left d u j).trans_le (D.2 j)) (fun j => (Fin.append_right d u j).trans_le (U.2 j)) i

private theorem join_d (d u : V n) (j : Fin n) (one : d j=1) : place (ds j) (Fin.append d u)=d := by
  funext i; by_cases h : i=j <;> simp [place,ds,Slot.value,h,one]
private theorem join_u (d u : V n) (z k : Fin n) (zero : u z=0) (one : u k=1) : place (us z k) (Fin.append d u)=u := by
  funext i
  by_cases e : i=z
  · subst i; simp [place,us,Slot.value,zero]
  · by_cases h : i=k
    · subst i; simp [place,us,Slot.value,e,one]
    · simp only [place,us,if_neg e,if_neg h,Slot.value,Fin.append_right]

abbrev C (f : Input n) (v : V n) := cubic (objective f) (fun r : ℚ => (r:ℝ)) v
abbrev P (f : Input n) (u d : V n) := polar (objective f) (fun r : ℚ => (r:ℝ)) u d

/-- A uniform facet curvature bound from the integral objective alone.
The radius witnessing isolation is absent from the bound. -/
theorem facet_margin (f : Input n) (d u : V n) (D : d∈box n) (U : u∈box n) (j z k : Fin n)
    (dj : d j=1) (uz : u z=0) (uk : u k=1) (root : C f d=0) (cop : ∀ v∈box n,0≤C f v)
    (iso : ∃ rho : ℝ,0 < rho ∧ ∀ v∈box n,v j=1 → C f v=0 → v∈closedBall d rho → v=d)
    (strict : ∀ b∈box n,b z=0 → b k=1 → 0 < P f b d) :
    1/((cap (n+n) f:ℝ)+1) < P f u d := by
  classical
  let X := ds j
  let Y := us z k
  let q := terms f X X X
  let g := polarTerms f Y X
  let Z := box (n+n) ∩ (place X ⁻¹' {d})
  let w : V (n+n) := Fin.append d u
  have xd (v : V (n+n)) : place X v j=1 := by simp [X,ds,place,Slot.value]
  have ze (v : V (n+n)) : place Y v z=0 := by simp [Y,us,place,Slot.value]
  have kz : k≠z := by intro e; subst k; linarith only [uk,uz]
  have on (v : V (n+n)) : place Y v k=1 := by simp [Y,us,place,Slot.value,kz]
  have qc (v : V (n+n)) : eval q v=C f (place X v) := term_eval .. 
  have gu (v : V (n+n)) : eval g v=P f (place Y v) (place X v) := polar_eval ..
  have ww : w∈Z := ⟨join_box d u D U,join_d d u j dj⟩
  have cp : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage (place_continuous X))
  obtain ⟨a,ha,ma⟩ := cp.exists_isMinOn ⟨w,ww⟩ (continuous_eval g).continuousOn
  have da : place X a=d := ha.2
  have positive : 0 < eval g a := by rw [gu,da]; exact strict _ (place_box _ _ ha.1) (ze _) (on _)
  obtain ⟨rho,pr,isol⟩ := iso
  have eq := fiber_root g q (polar_degree f Y X) (term_degree f X X X) (fun x hx => by rw [qc]; exact cop _ (place_box _ _ hx))
    (place X) (place_continuous X) a ha.1 (by rw [qc,da,root]) rho pr
    (fun x hx v0 close => by rw [da] at close ⊢; exact isol _ (place_box _ _ hx) (xd _) ((qc x).symm.trans v0) close)
    (fun x hx _ e => ma ⟨hx,e.trans da⟩)
  have sep := gap g q _ eq positive.ne'
  rw [abs_of_pos positive] at sep
  have non : (0:ℝ) ≤ CubicPenaltyPencil.gapCap g q := by
    exact_mod_cast (show (0:ℤ)≤CubicPenaltyPencil.gapCap g q by
      have := weight_nonneg g; have := weight_nonneg q; unfold CubicPenaltyPencil.gapCap CubicPencilHeight.cap; positivity)
  have bd : (CubicPenaltyPencil.gapCap g q:ℝ)≤(cap (n+n) f:ℝ) := by exact_mod_cast gap_le f Y X
  have lower := one_div_le_one_div_of_le (by linarith : 0 < (CubicPenaltyPencil.gapCap g q:ℝ)+1) (add_le_add_right bd 1)
  have reach : eval g a≤eval g w := ma ww
  rw [gu w,show place Y w=u from join_u d u z k uz uk,show place X w=d from join_d d u j dj] at reach
  exact lower.trans_lt (sep.trans_le reach)

end CubicSupportedHeight
