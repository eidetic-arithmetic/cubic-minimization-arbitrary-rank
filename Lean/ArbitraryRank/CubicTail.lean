import CubicDensity
import CubicDiagonalTest
import CubicRationalHull

/-! Kronecker approximation with a positive tail. The tail cutoff and
the target may both vary. This is needed for the induction enlarging
the space of directions reached. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Kronecker
open Filter Hyperreal
variable {ι : Type} [Fintype ι] {P : Op ι} {q y v : Space ι} {b d : ℝ*}

def Tail (P : Op ι) (q : Space ι) : Prop :=
  ∀ (x : Space ι) (b : ℝ*), ∃ (t : ℝ*) (m : Space ι), b < t ∧ HIntV m ∧
    TinyV (m - t • q - P x)

theorem approximate (hq : StdV q) (hy : StdV y) (hb : Std b) (he : Std d) (hp : 0 < d)
    (hw : ∃ (t : ℝ*) (m : Space ι), b < t ∧ HIntV m ∧ TinyV (m - t • q - y)) :
    ∃ (t : ℝ*) (m : Space ι), Std t ∧ ZedV m ∧ b < t ∧ ∀ i, |(m - t • q - y) i| < d := by
  obtain ⟨t,m,ht,hm,ha⟩ := hw
  obtain ⟨s,hs⟩ := track t
  obtain ⟨w,hw,hz⟩ := hm.track
  have hd : ∀ᶠ n in along, ∀ i, |(w n - s n • q - y) i| < d := by
    apply eventually_all.mpr
    intro i
    have hv := (hw.sub (hq.track.smul hs)).sub hy.track i
    have hn := ha i
    have hl : |(m - t • q - y) i| < d :=
      abs_lt.mpr ⟨he.neg.near.lt hn (neg_lt_zero.mpr hp),hn.lt he.near hp⟩
    exact (hv.abs.lt he.track).mp hl
  obtain ⟨n,hh,h⟩ := (((hb.track.lt hs).mp ht).and hd).exists
  exact ⟨_,_,hs.real n,hz n,hh,h⟩

theorem promote_tail (hP : StdMap P) (hq : StdV q)
    (h : ∀ x, StdV x → ∀ b, Std b → ∃ (t : ℝ*) (m : Space ι), b < t ∧ HIntV m ∧
      TinyV (m - t • q - P x)) : Tail P q := by
  intro x b
  obtain ⟨u,hu⟩ := trackV x
  obtain ⟨a,ha⟩ := track b
  let e := fun n : ℕ => 1 / ((n:ℝ*)+1)
  have he (n) : Std (e n) := Std.one.div ((Std.nat _).add Std.one)
  have hp (n) : 0 < e n := by unfold e;positivity
  choose s w hs hw hd hm using fun n => approximate hq (hP (hu.std n)) (ha.real n)
    (he n) (hp n) (h _ (hu.std n) _ (ha.real n))
  obtain ⟨t,ht⟩ := of_std_track hs
  obtain ⟨m,hz⟩ := of_std_trackV (fun n => (hw n).std)
  refine ⟨t,m,(ha.lt ht).mpr (Eventually.of_forall hd),fun i => ⟨_,hz i,fun n => hw n i⟩,?_⟩
  have het : Track e (1 / (ω + 1)) := Std.one.track.div (track_nat.add Std.one.track)
  intro i
  have hu' := ((hz.sub (hq.track.smul ht)).sub (hP.onTrack hu) i).abs
  apply Near.of_abs_le (show Tiny (1 / (ω + 1)) by rw [one_div];exact (huge_omega.add Lim.one).inv)
  exact (hu'.le het).mpr (Eventually.of_forall fun n => (hm n i).le)

#print axioms promote_tail
end CubicMin.Kronecker
