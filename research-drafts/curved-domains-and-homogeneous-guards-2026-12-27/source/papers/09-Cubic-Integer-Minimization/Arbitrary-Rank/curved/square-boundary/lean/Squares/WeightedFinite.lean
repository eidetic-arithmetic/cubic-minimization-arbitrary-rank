import Squares.Weighted

/-! The comparison controls entire sublevels, including all coordinates
left over from the rational projection. -/
noncomputable section
namespace Squares.One.Readings
open Joint Set
variable {I : Type} {D : Set (I → ℤ)} (S : Readings D) {d e : ℕ}
    {C : Circuit d e} {n : ℤ}

def record (z : Joint I d → ℤ) := (S.ordinary z,S.gap z,S.miss z,S.R (base z))

theorem record_injective : Function.Injective (S.record (d := d)) := by
  intro z w eq
  simp only [record,Prod.mk.injEq] at eq
  obtain ⟨ho,hg,hm,hr⟩ := eq
  have hx : S.X (base z) = S.X (base w) := congrArg Point.x ho
  have hy : S.M (base z) = S.M (base w) := congrArg Point.m ho
  rw [gap,gap,hx,hy,sub_left_inj] at hg
  rw [miss,miss,hx,sub_right_inj] at hm
  have hp := mul_left_cancel₀ S.pn.ne' hm
  have hb := S.recover _ _ hx hy hg hr
  have eq (v : Joint I d → ℤ) : write (base v) (Joint.price v) (S.ordinary v) = v :=
    write_view _ _ _ _
  exact (eq z).symm.trans (by rw [ho,hb,hp,eq])

variable [Fintype I]

def sublevel (C : Circuit d e) (n H : ℤ) :=
  {z ∈ domain D d | S.value C n z ≤ H}

theorem bounds (hd : 2 ≤ d) (hn : ¬ C.Accepts n) {z : Joint I d → ℤ}
    (hz : z ∈ domain D d) :
    0 ≤ C.cubic 6 n (S.ordinary z) ∧ 0 ≤ S.value C n z ∧
    C.cubic 6 n (S.ordinary z) ≤ S.N*S.value C n z ∧
    |S.gap z| ≤ S.N*S.value C n z ∧ |S.miss z| ≤ S.N*S.value C n z ∧
    ∀ i, |S.R (base z) i| ≤ S.N*S.value C n z := by
  have h₁ := nonmember_nonnegative hd (le_refl 6) hn (S.on_ordinary z)
  have h₂ := S.comparison C n hz
  have h₃ := S.costs hz
  have h₄ := sumSq_nonneg (S.R (base z))
  have h₅ := S.gap_nonneg hz
  have h₆ := abs_le_square (S.miss z)
  have h₇ := abs_nonneg (S.miss z)
  rw [abs_of_nonneg h₅]
  refine ⟨h₁,?_,by omega,by omega,by omega,fun i => ?_⟩
  · exact nonneg_of_mul_nonneg_right (by omega : 0 ≤ S.N*S.value C n z) S.pn
  have h₈ := (abs_le_square (S.R (base z) i)).trans
    (charge (fun j => (S.R (base z) j)^2) (fun _ => sq_nonneg _) i)
  omega

theorem finite (hd : 2 ≤ d) (hn : ¬ C.Accepts n) (H : ℤ) :
    (S.sublevel C n H).Finite := by
  let U := S.sublevel C n H
  have bo (z) (hz : z ∈ U) := S.bounds hd hn (z := z) hz.1
  have le (z) (hz : z ∈ U) := mul_le_mul_of_nonneg_left hz.2 S.pn.le
  have fo : Few U S.ordinary := by
    apply (nonmember_finite hd (le_refl 6) hn true (S.N*H)).subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨S.on_ordinary _,(bo z hz).2.2.1.trans (le z hz)⟩
  have fg : Few U S.gap := Few.of_abs (S.N*H) fun z hz =>
    (bo z hz).2.2.2.1.trans (le z hz)
  have fm : Few U S.miss := Few.of_abs (S.N*H) fun z hz =>
    (bo z hz).2.2.2.2.1.trans (le z hz)
  have fr : Few U (fun z => S.R (base z)) := Few.pi _ fun i =>
    Few.of_abs (S.N*H) fun z hz => ((bo z hz).2.2.2.2.2 i).trans (le z hz)
  have all : Few U S.record := fo.pair (fg.pair (fm.pair fr Prod.mk) Prod.mk) Prod.mk
  exact Set.Finite.of_finite_image all S.record_injective.injOn

theorem zero_record (hd : 2 ≤ d) (hn : ¬ C.Accepts n) {z : Joint I d → ℤ}
    (hz : z ∈ domain D d) (h : S.value C n z = 0) :
    S.record z = (start d (fun _ => 0),0,0,0) := by
  obtain ⟨_,_,ho,hg,hm,hr⟩ := S.bounds hd hn hz
  simp only [h,mul_zero,abs_nonpos_iff] at ho hg hm hr
  exact Prod.ext (origin_rigidity hd le_rfl hn (S.on_ordinary z) ho)
    (Prod.ext hg (Prod.ext hm (funext hr)))

end Squares.One.Readings
