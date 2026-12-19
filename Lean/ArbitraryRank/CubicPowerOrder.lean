import CubicPowerGap

/-! Rational directions realizing the required weak orders are
obtained by simultaneous recurrence at a real point. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.PowerSystem
open Filter
variable {ι : Type} [Fintype ι] {M : Op ι} {d : SignDomain M}
  {x y v : Space ι} (s : PowerSystem ι)

def OrderAt (v x : Space ι) : Prop :=
  ∀ j i k, (s.row j).l i v < (s.row j).l k v → (s.row j).l i x < (s.row j).l k x

theorem order_direction (hx : StdV x) (hv : x ∈ d.V) (ho : x ∉ d.U) :
    ∃ v, ZedV v ∧ d.Direction v ∧ s.OrderAt v x := by
  obtain ⟨t,m,ht,hm,hk,he⟩ := Kronecker.dense_hull hx ((hull x).zero_mem)
  rw [sub_zero] at he
  have hmv := d.big.contains hv hk
  have hmu : m ∉ d.U := by
    intro hu
    have hn := (he.smul ht.inv).add hx.near
    rw [smul_sub,inv_smul_smul₀ ht.pos.ne',sub_add_cancel,zero_smul,zero_add] at hn
    exact ho (d.small.shadow (d.U.smul_mem _ hu) hn)
  obtain ⟨u,hu,hz⟩ := hm.track
  have hh : ∀ᶠ n in along, s.OrderAt (u n) x := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    let r := s.row j
    by_cases he' : r.l i x < r.l k x
    · exact Eventually.of_forall fun _ _ => he'
    have hl : IntL (r.l i - r.l k) := fun a => (r.int i a).sub (r.int k a)
    have hs := return_wall ht hm he hl (sub_nonneg.mpr (le_of_not_gt he'))
    have ht' := ((r.int k).rat.std.onTrack hu).le ((r.int i).rat.std.onTrack hu)
    exact (ht'.mp (sub_nonneg.mp hs)).mono fun _ h hlt => False.elim (not_lt_of_ge h hlt)
  have hu' := (d.small.track hu).not.mp hmu
  by_contra hn
  apply hu'
  filter_upwards [(d.big.track hu).mp hmv,hh] with n h₁ h₃
  by_contra h₂
  exact hn ⟨_,hz n,⟨(hz n).rat,h₁,h₂⟩,h₃⟩

#print axioms order_direction
end CubicMin.PowerSystem
