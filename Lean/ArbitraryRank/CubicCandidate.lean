import CubicPreference

/-! Reduction from a preferred point of the relaxation in the original
input coordinates to the exact split in a saturated affine chart. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {n k : ℕ} {p : Input n} {x : Space (Fin n)} {y : Space (Fin k)} {z : ℤ}

namespace Slice
variable (s : Slice n k)

theorem plus (y v : Space (Fin k)) : s.atPoint (y+v) = s.atPoint y + s.M v := by
  rw [atPoint,atPoint,map_add,add_assoc]
theorem minus (y v : Space (Fin k)) : s.atPoint (y-v) = s.atPoint y - s.M v := by
  rw [atPoint,atPoint,map_sub,add_sub_assoc]

theorem no_tie (hy : Free y) {v} (hv : ZedV v) (hn : v ≠ 0)
    (ha : measure (s.atPoint y) ≤ measure (s.atPoint y + s.M v))
    (hb : measure (s.atPoint y) ≤ measure (s.atPoint y - s.M v)) : False := by
  have h := bounded_dot (s.int hv) ha hb
  rw [atPoint,map_add] at h
  have hz := (dot_integral (s.int hv)).eval s.origin
  have hl : Lim (dot (s.M v) (s.M y)) := by
    simpa only [add_sub_cancel_left] using h.sub hz.std.lim
  have hr : IntL ((dot (s.M v)).comp s.M) :=
    fun i => (dot_integral (s.int hv)).eval (s.int (unitV_zed i))
  have he := hy hr.rat hl v
  rw [LinearMap.comp_apply,dot_self] at he
  exact (measure_pos (show s.M v ≠ 0 from fun he => hn (s.inj (he.trans (map_zero _).symm)))).ne' he

theorem strict (hy : Free y) (ha : p.admissible (s.atPoint y))
    (hp : p.Preferred (s.atPoint y)) : (s.model p).StrictMoves y := by
  intro v hv hn
  have h1 := s.move hy ha (v := y + v) (by simpa using hv.std.neg.lim)
  have h2 := s.move hy ha (v := y - v) (by simpa using hv.std.lim)
  rw [s.plus] at h1
  rw [s.minus] at h2
  have hl := hp (s.int hv) h1
  have hr := hp (show ZedV (-s.M v) from fun i => (s.int hv i).neg)
    (by rw [← sub_eq_add_neg];exact h2)
  rw [← sub_eq_add_neg] at hr
  rw [objective,objective,objective,s.plus,s.minus]
  by_contra! he
  exact s.no_tie hy hv hn (hl.2 (by linarith only [hl.1,hr.1,he]))
    (hr.2 (by linarith only [hl.1,hr.1,he]))

end Slice

namespace Input

def ReturnCuts (p : Input n) (x : Space (Fin n)) : Prop :=
  ∀ ⦃k⦄ (s : Slice n k) ⦃y⦄, s.atPoint y = x → p.admissible s.o →
    (s.model p).K y → (s.model p).Returns y

theorem returns (hb : p.bounded) (hx : ZedV x) : p.ReturnCuts x := by
  intro k s y he ha hy
  have hv := (s.zed_iff y).mp (he.symm ▸ hx)
  exact (s.grid_lower p ha hb).returns (s.walls_integral p) hv hy

structure Candidate (p : Input n) (z : ℤ) (x : Space (Fin n)) : Prop where
  feasible : p.admissible x
  cost : p.eval x ≤ (z : ℝ*)
  linear : LinearCuts x
  localMove : p.Preferred x
  returns : p.ReturnCuts x

theorem candidate_iff (hb : p.bounded) :
    p.reaches z ↔ ∃ x, ZedV x ∧ p.Candidate z x := by
  constructor
  · intro hz
    obtain ⟨x,hx,ha,he,hp⟩ := preferred hb hz
    exact ⟨x,hx,ha,he,hx.linear,hp,returns hb hx⟩
  · rintro ⟨x,hx,hc⟩
    exact (p.reaches_iff z).mpr ⟨x,hx,hc.feasible,hc.cost⟩

theorem Candidate.chart (h : p.Candidate z x) (hb : p.bounded) (hn : ¬p.reaches z) :
    ∃ k, Nonempty (Fin k) ∧ ∃ s : Slice n k, ∃ y, s.atPoint y = x ∧ (s.model p).Chart y := by
  obtain ⟨k,s,y,he,hy,ha,hd⟩ := Slice.locate h.linear h.feasible
  have hx : p.admissible (s.atPoint y) := he.symm ▸ h.feasible
  have hp : p.Preferred (s.atPoint y) := he.symm ▸ h.localMove
  have h0 : (s.model p).F y ≤ (z : ℝ*) := by rw [s.objective,he]; exact h.cost
  refine ⟨k,?_,s,y,he,s.rational p,s.walls_integral p,s.grid_lower p ha hb,
    hd,hy,s.strict hy hx hp,h.returns s he ha hd.inner.K,_,(Std.int z).lim,h0⟩
  by_contra! hi
  exact hn (s.reaches p z (x := y) (fun i => isEmptyElim i) hx h0)

theorem Candidate.separate (h : p.Candidate z x) (hb : p.bounded) (hn : ¬p.reaches z)
    (hs : ∀ ⦃k⦄ (s : Slice n k) ⦃y⦄, s.atPoint y = x → Free y → ShortAt (aff y)) :
    ∃ k, ∃ s : Slice n k, ∃ y d w t, s.atPoint y = x ∧ (s.model p).Chart y ∧
      (s.model p).EndFlag y d w ∧ Large (s.model p).marked (s.model p).rays (hor (y-w)) t := by
  obtain ⟨k,hk,s,y,he,hy⟩ := h.chart hb hn
  obtain ⟨d,w,t,hf,ht⟩ := hy.separate (hs s he hy.free)
  exact ⟨k,s,y,d,w,t,he,hy,hf,ht⟩

end Input

#print axioms Input.candidate_iff
#print axioms Input.Candidate.separate
end CubicMin
