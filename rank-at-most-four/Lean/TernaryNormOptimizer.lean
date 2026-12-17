import TernaryNormTranslation
import TernaryNegativeSecondOrder

/-! Uniform optimization with unrestricted quadratic, linear and constant
terms when the leading cubic has the stated cubic-field origin chart. The
field, its embeddings and the sign of the quadratic term are erased. -/
namespace TernaryNormOptimizer
open CubicPolyhedra TernaryLeading TernarySecondOrder TernaryRationalZero TernaryAffineDescent
open CubicFieldQuadraticJet CubicFieldNormChart CubicFieldAffineOptimizer TernaryUnitDescent
open TernaryNormTranslation CubicFieldPerturbation TernarySlices IntegerLineOptimizer
open TernaryNegativeSecondOrder NumberField
open scoped NumberField

def probe (f : Objective 3) := perturbed (homogeneous f) (-1) 0

theorem probe_leading (f : Objective 3) (x : Fin 3 → ℝ) : form (probe f) x=form f x :=
  (perturb_leading ..).trans ((homogeneous_spec f).1 x)

theorem nonzero_of_face {x : Fin 3 → ℝ} (h : face x) : x≠0 := by
  rintro rfl; obtain ⟨j,hj⟩ := h.2; simp at hj

theorem axis_of_escape (f : Objective 3) (hc : copositive f) (u : EscapeTrial) (h : escapes (probe f) u) :
    ∃ d,face d ∧ form f d=0 := by
  by_contra hn
  have hs : Strict (probe f) := by
    intro x hx; rw [probe_leading]
    exact lt_of_le_of_ne (hc x (fun i => (hx.1 i).1)) (fun he => hn ⟨x,hx,he.symm⟩)
  obtain ⟨D,hD⟩ := grid_exists _ hs
  have hm := TernaryCoercive.positive_correct (probe f) hD
  obtain ⟨x,hx,hv⟩ := TernaryFieldEscape.unbounded h (evaluate (probe f) (TernaryCoercive.boxMinimum _ (TernaryCoercive.cutoff _ D)))
  exact (not_lt_of_ge (hm.2 x hx)) hv

theorem homogeneous_jet (f : Objective 3) (x v : Fin 3 → ℝ) :
    derivH (homogeneous f) x v=derivH f x v := by
  have h := derivative (homogeneous f) x v
  simp_rw [(homogeneous_spec f).1] at h
  exact h.unique (derivative f x v)

abbrev ShiftTrial := Weights × Weights × ℚ × CubicFieldAffineOptimizer.Trial
abbrev Trial := Sum (ℕ × ℕ) (Sum ((ℕ × ℕ) × EscapeTrial) ShiftTrial)

def candidate (f : Objective 3) (t : ShiftTrial) := perturbed (translate f t.1) t.2.1 t.2.2.1

def pass (f : Objective 3) : Trial → Prop
  | .inl p => admissible f p
  | .inr (.inl (p,u)) => admissible (flipped f) p ∧ escapes (probe f) u
  | .inr (.inr t) => TernaryCubicOptimizer.same f (candidate f t)=true ∧
      CubicFieldAffineOptimizer.pass (candidate f t) t.2.2.2

instance (f : Objective 3) (t : Trial) : Decidable (pass f t) := by
  rcases t with p|⟨p,u⟩|s <;> unfold pass <;> infer_instance

def run (f : Objective 3) (hc : copositive f) : (t : Trial) → pass f t → Answer (Point 3)
  | .inl p,h => TernarySecondOrder.solve f hc (fun x hx hz => grid_sign f h hx hz)
  | .inr (.inl _),_ => .unbounded
  | .inr (.inr t),h => CubicFieldAffineOptimizer.run (candidate f t) t.2.2.2 h.2

theorem run_correct (f : Objective 3) (hc : copositive f) (t : Trial) (h : pass f t) :
    Correct (evaluate f) nonneg (run f hc t h) := by
  rcases t with p|⟨p,u⟩|s
  · exact TernarySecondOrder.solve_correct f hc (fun _ hx hz => grid_sign f h hx hz)
  · obtain ⟨d,hd,hz⟩ := axis_of_escape f hc u h.2
    have hm := grid_sign (flipped f) h.1 hd ((flip_parts f d).1.trans hz)
    rw [(flip_parts f d).2] at hm
    exact TernaryNegativeSecondOrder.unbounded f (fun i => (hd.1 i).1) hz (neg_pos.mp hm)
  · have he : evaluate f=evaluate (candidate f s) := funext (TernaryCubicOptimizer.same_eval h.1)
    exact he.symm ▸ CubicFieldAffineOptimizer.run_correct (candidate f s) _ h.2

variable {K : Type*} [Field K] [NumberField K]

theorem chart_copositive (f : Objective 3) (c : Origin K f) : copositive f := by
  intro x hx; rw [← (homogeneous_spec f).1]
  exact copositive_chart _ c.toChart x hx

theorem terminates (f : Objective 3) (c : Origin K f) : ∃ t,pass f t := by
  let g := homogeneous f
  have hc := chart_copositive f c
  have good (h : positiveAtZeros f) : ∃ t,pass f t := by
    obtain ⟨p,hp⟩ := TernarySecondOrder.terminates f hc h
    exact ⟨.inl p,hp⟩
  by_cases hroot : ∃ d,face d ∧ form f d=0
  · obtain ⟨d,hface,hz⟩ := hroot
    have hd := fun i => (hface.1 i).1
    have hne := nonzero_of_face hface
    have hg : form g d=0 := ((homogeneous_spec f).1 d).trans hz
    have rays {x : Fin 3 → ℝ} (hx : face x) (hzx : form f x=0) : ∃ k : ℝ,0<k ∧ x=k • d :=
      same_axis g c.toChart hd hne hg.le (fun i => (hx.1 i).1) (nonzero_of_face hx)
        (((homogeneous_spec f).1 x).trans hzx).le
    rcases lt_trichotomy (quad f d) 0 with hm|he|hp
    · have hf : copositive (flipped f) := fun x hx => by rw [(flip_parts f x).1]; exact hc x hx
      have hpos : positiveAtZeros (flipped f) := by
        intro x hx hz'; rw [(flip_parts f x).1] at hz'
        obtain ⟨k,hk,rfl⟩ := rays hx hz'
        rw [(flip_parts f _).2,quad_scale]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hk) hm)
      obtain ⟨p,hp'⟩ := TernarySecondOrder.terminates _ hf hpos
      have hw : linearR (-1) d<0 := by
        have hsum := face_sum_pos hface
        simp [linearR,Fin.sum_univ_three,sumR] at hsum ⊢; linarith
      obtain ⟨u,hu⟩ := field_escape g (-1) 0 c.toChart c.distinct hd hne hg.le hw
      exact ⟨.inr (.inl (p,u)),hp',hu⟩
    · obtain ⟨E⟩ := field_expansion g c.toChart c.distinct hd hne hg.le
      obtain ⟨v,hv⟩ := (translation_iff g f c.toChart E hg).1 he
      have hq (x) : quad f x=quad (translate f v) x := by
        rw [hv,homogeneous_jet,(translation f v).2.1]
      obtain ⟨w,b,hs⟩ := affine_remainder f (translate f v) (fun x => ((translation f v).1 x).symm) hq
      let c' := shiftedChart f v c
      obtain ⟨u,hu⟩ := CubicFieldAffineOptimizer.terminates _ w b c' c.distinct
      exact ⟨.inr (.inr (v,w,b,u)),TernaryUnitSearch.same_of_values _ _ (fun z => hs _),hu⟩
    · apply good; intro x hx hz'
      obtain ⟨k,hk,rfl⟩ := rays hx hz'
      rw [quad_scale]; exact mul_pos (sq_pos_of_pos hk) hp
  · exact good (fun x hx hz => False.elim (hroot ⟨x,hx,hz⟩))

def solve (f : Objective 3) (c : Nonempty (Origin K f)) : Answer (Point 3) :=
  let h := c.elim (terminates f)
  run f (c.elim (chart_copositive f)) _ (Encodable.choose_spec h)

theorem solve_correct (f : Objective 3) (c : Nonempty (Origin K f)) :
    Correct (evaluate f) nonneg (solve f c) := run_correct ..

end TernaryNormOptimizer
