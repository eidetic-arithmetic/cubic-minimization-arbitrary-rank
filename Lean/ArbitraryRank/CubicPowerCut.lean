import CubicPowerRelation

/-! A cancellation gives a quotient of two distinct characters.
Translate the whole test and restrict the exponent lattice. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {s : PowerSystem ι} {v : Space ι}

structure Cut (d : SignDomain M) where
  l : Form ι
  rat : RatL l
  ker : d.U ≤ LinearMap.ker l
  sep : ∃ x ∈ d.V, l x ≠ 0

abbrev PowerRow.Pair (r : PowerRow ι) := {p : r.I × r.I // p.1 ≠ p.2}

def PowerSystem.Clean.cut (hc : s.Clean d) (j : s.J) (p : (s.row j).Pair) : Cut d where
  l := (s.row j).l p.val.1 - (s.row j).l p.val.2
  rat i := (((s.row j).int _).rat i).sub (((s.row j).int _).rat i)
  ker := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.mem_ker.mp (hc.avoid j _ hx),
      LinearMap.mem_ker.mp (hc.avoid j _ hx),sub_zero]
  sep := by
    obtain ⟨x,hx,h⟩ := hc.sep j _ _ p.property
    exact ⟨_,hx,sub_ne_zero.mpr h⟩

namespace Cut
variable (k : Cut d) (a : ℝ*)

def domain (h : LogEnvelope M) := d.restrict h k.rat k.ker

theorem degree (h : LogEnvelope M) : (k.domain h).degree < d.degree :=
  d.restrict_lt h k.rat k.ker k.sep

def Hit (s : PowerSystem ι) : Prop :=
  ∃ x ∈ d.V, ZedV x ∧ s.Pass (M x) ∧ k.l (M x) = k.l (M (d.representative k.l a))

theorem hit (hx : v ∈ d.V) (hz : ZedV v) (hp : s.Pass (M v)) (he : k.l (M v) = a) :
    k.Hit a s :=
  ⟨_,hx,hz,hp,he.trans ((d.representative_spec k.l a).2.2 v hx hz he).symm⟩

theorem hit_iff (h : LogEnvelope M) (hl : LogEntries M) (hc : s.Clean d) :
    k.Hit a s ↔
      (s.shift (hl.alg (d.representative_spec k.l a).2.1)).Projected (k.domain h) := by
  let r := d.representative k.l a
  have hr : r ∈ d.V := (d.representative_spec k.l a).1
  have hz : ZedV r := (d.representative_spec k.l a).2.1
  have ha : (s.shift (hl.alg hz)).Avoids (k.domain h).U := hc.avoid.shift _
  rw [ha.projected]
  constructor
  · rintro ⟨x,hx,hz',hp,he⟩
    refine ⟨x-r,d.cut_mem (d.V.sub_mem hx hr) (hz'.sub hz).rat ?_,hz'.sub hz,?_⟩
    · rw [map_sub,map_sub,sub_eq_zero]
      exact he
    · rw [PowerSystem.shift_pass,← map_add,sub_add_cancel]
      exact hp
  · rintro ⟨x,hx,hz',hp⟩
    refine ⟨x+r,d.V.add_mem (d.cut_le _ hx) hr,hz'.add hz,?_,?_⟩
    · rw [map_add]
      exact (PowerSystem.shift_pass _ _).mp hp
    · rw [map_add,map_add,show k.l (M x) = 0 from d.cut_zero _ hx,zero_add]

#print axioms hit_iff
end Cut
end CubicMin
