import CubicKernelBasis
import CubicChartSplit

/-! Descent to a saturated chart on which every nonzero rational
functional is unlimited. Rounding on that chart produces an actual
feasible lattice base, including in a lower-dimensional polyhedron. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {n k m : ℕ} {p : Input n} {x : Space (Fin n)} {y : Space (Fin k)}

/-- The one-form lattice tests on all fixed saturated slices. -/
def LinearCuts (x : Space (Fin n)) : Prop :=
  ∀ ⦃k⦄ (s : Slice n k) ⦃y⦄, s.atPoint y = x →
    ∀ ⦃l⦄, IntL l → Lim (l y) → ∃ v, ZedV v ∧ l v = l y

theorem ZedV.linear (hx : ZedV x) : LinearCuts x :=
  fun _ s y h _ _ _ => ⟨y,(s.zed_iff _).mp (h.symm ▸ hx),rfl⟩

namespace Slice

def full (n : ℕ) : Slice n n :=
  ⟨0,LinearMap.id,ZedV.zero,ZMap.id,Function.injective_id,Primitive.id⟩

@[simp] theorem full_apply (x : Space (Fin n)) : (full n).atPoint x = x := by simp [full,atPoint]

def restrict (s : Slice n k) (r : Slice k m) : Slice n m :=
  ⟨s.atPoint r.o,s.M.comp r.M,s.integral r.origin,s.int.comp r.int,
    s.inj.comp r.inj,s.primitive.comp r.primitive⟩

theorem restrict_apply (s : Slice n k) (r : Slice k m) (v : Space (Fin m)) :
    (s.restrict r).atPoint v = s.atPoint (r.atPoint v) := by
  simp [atPoint,restrict,add_assoc]

theorem smaller (h : LinearCuts x) (s : Slice n k) (he : s.atPoint y = x)
    (hy : ¬Free y) : ∃ m < k, ∃ r : Slice n m, ∃ v, r.atPoint v = x := by
  rw [free_iff_int] at hy
  push Not at hy
  obtain ⟨l,hl,hb,z,hz⟩ := hy
  obtain ⟨u,hu,h0⟩ := h s he hl hb
  obtain ⟨m,hm,N,hN,hi,hp,ho⟩ := int_kernel_basis hl
    (show l ≠ 0 from fun e => hz (by rw [e];rfl))
  obtain ⟨v,hv⟩ := ho (y-u) (by rw [map_sub,h0,sub_self])
  let r : Slice k m := ⟨u,N,hu,hN,hi,hp⟩
  have hh : r.atPoint v = y := by change u + N v = _;rw [hv,add_sub_cancel]
  exact ⟨m,hm,s.restrict r,v,by rw [restrict_apply,hh,he]⟩

theorem free_chart (h : LinearCuts x) :
    ∃ k, ∃ s : Slice n k, ∃ y, s.atPoint y = x ∧ Free y := by
  classical
  have ht : ∃ k, ∃ s : Slice n k, ∃ y, s.atPoint y = x := ⟨n,full n,x,full_apply _⟩
  obtain ⟨s,y,he⟩ := Nat.find_spec ht
  refine ⟨_,s,_,he,?_⟩
  by_contra hn
  obtain ⟨m,hm,hr⟩ := smaller h s he hn
  exact (Nat.find_min ht hm) hr

theorem wall_huge (s : Slice n k) (hy : Free y) (ha : p.admissible (s.atPoint y))
    (w : Wall n) (hw : w ∈ p.walls) (hn : s.normal w ≠ 0) : Huge (s.normal w y) := by
  have he := ha _ hw
  rw [s.translate] at he
  have hb : Lim (w.atPoint s.o) :=
    ((Std.int _).add (w.integral.rat.std s.origin.std)).lim
  have ht : Huge (w.atPoint s.o + s.normal w y) := by
    apply huge_of_nonneg he
    intro hh
    have hl : Lim (s.normal w y) := by simpa only [add_sub_cancel_left] using hh.sub hb
    exact hn <| LinearMap.ext <| hy (s.int_normal w).rat hl
  simpa only [add_sub_cancel_left] using ht.sub hb

theorem deep (s : Slice n k) (hy : Free y) (ha : p.admissible (s.atPoint y)) :
    (s.model p).Deep y := fun j =>
  s.wall_huge hy ha _ (p.walls.get_mem _) j.property

theorem move (s : Slice n k) (hy : Free y) (ha : p.admissible (s.atPoint y))
    {v} (hv : LimV (y-v)) : p.admissible (s.atPoint v) := by
  intro w hw
  rw [s.translate]
  by_cases hn : s.normal w = 0
  · have hh := ha w hw
    rw [s.translate,hn] at hh
    rw [hn]; exact hh
  have hh := s.wall_huge hy ha w hw hn
  have hl := ((s.int_normal w).rat.std.eval hv.near).lim
  rw [map_sub] at hl
  have ht := hh.sub hl
  rw [sub_sub_cancel] at ht
  rw [add_comm]
  exact (ht.add ((Std.int _).add (w.integral.rat.std s.origin.std)).lim).pos.le

theorem anchor (s : Slice n k) (hy : Free y) (ha : p.admissible (s.atPoint y)) :
    ∃ v, ZedV v ∧ p.admissible (s.atPoint v) := by
  choose v hv he using fun i => hint_floor (y i)
  have hh := s.move hy ha (v := v) he
  obtain ⟨u,hu,hz⟩ := HIntV.track (a := v) hv
  have ht : ∀ᶠ i in along, p.admissible (s.atPoint (u i)) := by
    have hj : ∀ᶠ i in along, ∀ j : Fin p.walls.length, 0 ≤ (p.walls.get j).atPoint (s.atPoint (u i)) := by
      apply eventually_all.mpr
      intro j
      let w := p.walls.get j
      have hw := ((Std.int w.offset).track.add
        (w.integral.rat.std.onTrack (s.origin.std.track.add (s.int.rat.std.onTrack hu))))
      exact hw.nonneg.mp (hh w (p.walls.get_mem j))
    filter_upwards [hj] with i hi w hw
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    exact hi j
  obtain ⟨i,hi⟩ := ht.exists
  exact ⟨_,hz i,hi⟩

theorem locate (h : LinearCuts x) (ha : p.admissible x) :
    ∃ k, ∃ s : Slice n k, ∃ y, s.atPoint y = x ∧ Free y ∧ p.admissible s.o ∧
      (s.model p).Deep y := by
  obtain ⟨k,s,y,rfl,hy⟩ := free_chart h
  obtain ⟨v,hv,h0⟩ := s.anchor hy ha
  let r : Slice n k := {s with o := s.atPoint v, origin := s.integral hv}
  have he : r.atPoint (y-v) = s.atPoint y := by
    simp [r,atPoint,map_sub,add_assoc]
  have hh : Free (y-v) := by
    intro l hl ht
    have hv' := (hl.std hv.std).lim
    rw [map_sub] at ht
    exact hy hl (by simpa only [sub_add_cancel] using ht.add hv')
  exact ⟨_,r,y-v,he,hh,h0,r.deep hh (by rw [he];exact ha)⟩

end Slice
#print axioms Slice.locate
end CubicMin
