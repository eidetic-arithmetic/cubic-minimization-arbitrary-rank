import CubicPowerLimit
import CubicPowerSystem

/-! Turning a leading-sign witness, with arbitrary real offset, back
into an actual integer exponent vector in the original domain. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open Filter
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {x y v : Space ι} {s : PowerSystem ι}

def LogEntries (M : Op ι) : Prop := ∀ i, IsRealLog (mat M i)

theorem LogEntries.std (h : LogEntries M) : StdMap M := by
  apply std_of_mat
  intro i
  obtain ⟨r,hr,-⟩ := h i
  rw [hr]
  exact Std.real r

namespace PowerSystem
theorem standard (hm : StdMap M) (hs : s.Strict) (hx : x ∈ d.V) (hz : HIntV x)
    (hp : ∀ j, 0 < (s.row j).eval (M x)) : s.Feasible d := by
  obtain ⟨u,hu,he⟩ := hz.track
  have hh : ∀ᶠ n in along, ∀ j, 0 < (s.row j).eval (M (u n)) :=
    eventually_all.mpr fun j => ((s.row j).track (hm.onTrack hu)).pos.mp (hp j)
  obtain ⟨n,hn,h⟩ := (((d.big.track hu).mp hx).and hh).exists
  refine ⟨_,hn,he n,fun j => ?_⟩
  rw [ite_eq_left (hs j)]
  exact h j

theorem lift (h : LogEnvelope M) (S : RealLogIndependence) (hl : LogEntries M)
    (hc : s.Clean d) (hs : s.Strict) (hv : d.Direction v)
    (hx : x ∈ d.V) (hz : ZedV x) (hy : y ∈ hull (M v)) (he : StdV y)
    (hp : (s.leading v).Pass (M x + y)) : s.Feasible d := by
  obtain ⟨t,m,ht,hm,hu,ha⟩ := h.dense S hl hv.rat hy
  have hi : m ∈ d.V := d.big.contains (d.move hv.mem) hu
  refine standard hl.std hs (d.V.add_mem hx hi) (hz.hint.add hm) (fun j => ?_)
  have hn : NearV (M (x+m) - t • v) (M x + y) := by
    have hh := ((hl.std hz.std).add he).near.add ha
    rw [add_zero] at hh
    rw [map_add]
    convert hh using 1
    abel
  exact (s.row j).lift (hc.full j) hv.rat.std ht hn (leading_pass.mp hp j)

#print axioms lift
end PowerSystem
end CubicMin
