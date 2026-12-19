import CubicTriple

/-! The coefficient system for affine infinitesimal symmetries. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Marked
open LinearMap Module

abbrev Row (ι : Type) := ι ⊕ ι × ι × ι

variable {ι : Type} [Fintype ι] (f : Marked ι)

def equations : MapV (ι × ι) (Row ι) where
  toFun X
    | .inl i => f.time (lin X (unitV i))
    | .inr (i,j,k) => f.jet (lin X) (unitV i) (unitV j) (unitV k)
  map_add' := by
    intro X Y
    funext r
    rcases r with i|⟨i,j,k⟩
    · simp [lin_add]
    · simp [lin_add,jet_apply]; ring
  map_smul' := by
    intro t X
    funext r
    rcases r with i|⟨i,j,k⟩
    · simp [lin_smul]
    · simp [lin_smul,jet_apply]; ring

def dim : ℕ := nullity f.equations

theorem eq_time (X : Entries ι ι) (i : ι) :
    f.equations X (.inl i) = f.time (lin X (unitV i)) := rfl
theorem eq_slot (X : Entries ι ι) (i j k : ι) :
    f.equations X (.inr (i,j,k)) = f.jet (lin X) (unitV i) (unitV j) (unitV k) := rfl

theorem equations_iff (X : Entries ι ι) :
    f.equations X = 0 ↔ f.Symmetry (lin X) := by
  constructor
  · intro h
    refine ⟨?_,Trilin.vanish fun i j k => congrFun h (.inr (i,j,k))⟩
    intro x
    rw [← unitV_sum x,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,show f.time (lin X (unitV i)) = 0 from congrFun h (.inl i),smul_zero]
  · intro h
    funext r
    rcases r with i|⟨i,j,k⟩
    · exact h.1 _
    · exact h.2 _ _ _

variable {f} {g : Marked ι} {D : Op ι} {R : ℝ* → ℝ* → Prop}

theorem Real.equations (hr : f.Real) : StdMap f.equations := by
  intro X hx r
  rcases r with i|⟨i,j,k⟩
  · exact hr.1 (hx.lin (unitV_std i))
  · have hi := unitV_std i
    have hj := unitV_std j
    have hk := unitV_std k
    exact ((hr.2 (hx.lin hi) hj hk).add (hr.2 hi (hx.lin hj) hk)).add (hr.2 hi hj (hx.lin hk))

theorem Symmetry.project (h : f.Symmetry D) (hr : f.Real) (π : Retraction) :
    f.Symmetry (π.project D) := by
  exact (f.equations_iff _).mp (π.kernel hr.equations
    ((f.equations_iff (mat D)).mpr (by rwa [lin_mat])))

structure Related (R : ℝ* → ℝ* → Prop) (f g : Marked ι) : Prop where
  time : ∀ i, R (f.time (unitV i)) (g.time (unitV i))
  slots : ∀ i j k, R (f.B (unitV i) (unitV j) (unitV k))
    (g.B (unitV i) (unitV j) (unitV k))

theorem Related.pair (hr : Related R f g) (hz : R 0 0)
    (ha : ∀ ⦃x y z t⦄, R x y → R z t → R (x+z) (y+t)) :
    Elim.Pair R f.equations g.equations := by
  classical
  rintro (i|⟨i,j,k⟩) ⟨l,m⟩
  · simp only [Elim.entry,eq_time,lin_basis]
    split
    · exact hr.time _
    · simpa using hz
  · simp only [Elim.entry,eq_slot,jet_apply,lin_basis]
    refine ha (ha ?_ ?_) ?_
    all_goals
      split
      · exact hr.slots _ _ _
      · simpa using hz

theorem Related.detect {G : Grid} {T : ℝ*} (hr : Related (G.Match T) f g)
    (hT : Huge T) : g.dim ≤ f.dim :=
  Elim.compare (G.relation hT) (hr.pair (Grid.Match.refl G hT Zed.zero.rat)
    (fun _ _ _ _ => Grid.Match.add hT))

theorem Related.lift (hr : Related Elim.spec f g) (hd : f.dim ≤ g.dim)
    (hD : StdMap D) (hs : f.Symmetry D) :
    ∃ E, NearV (mat E) (mat D) ∧ g.Symmetry E := by
  have he := hr.pair Std.zero.near (fun _ _ _ _ => Near.add)
  have h : f.equations (mat D) = 0 := (f.equations_iff _).mpr (by rwa [lin_mat])
  obtain ⟨Y,hY,hY'⟩ := Elim.lift he hd hD.mat h
  exact ⟨lin Y,by rwa [mat_lin],(g.equations_iff _).mp hY'⟩

#print axioms Related.lift
end CubicMin.Marked
