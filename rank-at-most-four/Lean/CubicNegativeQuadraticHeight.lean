import CubicFloorTaylor
import CubicOrdinarySlabHeight

namespace CubicNegativeQuadraticHeight
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicMomentRows CubicPenaltyLimit CubicPenaltyPencil CubicQuadraticThreshold
variable {n : ℕ}

theorem sparse_degree (f : Input n) : ∀ s∈sparse f,degree s.2≤3 := by
  intro s hs; obtain ⟨⟨b,m⟩,_,rfl⟩ := List.mem_map.mp hs
  cases m <;> simp [exponent,degree_add,degree_axis,show degree (0 : Exponent n)=0 by simp [degree]]
theorem weight_sparse (f : Input n) : weight (sparse f)=CubicPolarChart.mass f := by
  simp [sparse,weight,CubicPolarChart.mass,List.map_map,Function.comp_def]

theorem negative_minimum (f : Input n) (nn : ∀ u∈box n,0≤value (part 3 f) u)
    (v : V n) (hv : v∈box n) (z : value (part 3 f) v=0) (neg : value (part 2 f) v<0) :
    ∃ d∈box n,value (part 3 f) d=0 ∧ 1/(CubicPolarChart.cap n f+1:ℝ) < -value (part 2 f) d := by
  let g := sparse (part 2 f)
  let q := sparse (part 3 f)
  obtain ⟨d,hd,best⟩ := (compact_locus q).exists_isMinOn ⟨v,hv,z⟩ (continuous_eval g).continuousOn
  have bad : eval g d<0 := (best (show v∈locus q from ⟨hv,z⟩)).trans_lt neg
  have gap := minimum_gap g q (sparse_degree _) (sparse_degree _) nn d hd best bad.ne
  rw [abs_of_neg bad] at gap
  have a : weight g≤CubicPolarChart.mass f := (weight_sparse _).trans_le (mass_part ..)
  have b : weight q≤CubicPolarChart.mass f := (weight_sparse _).trans_le (mass_part ..)
  have pa := weight_nonneg g; have pb := weight_nonneg q
  have cap : gapCap g q≤CubicPolarChart.cap n f := by
    unfold gapCap CubicPolarChart.cap CubicPencilHeight.cap
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) _) (by positivity)
  have pos : 0≤gapCap g q := by unfold gapCap CubicPencilHeight.cap; positivity
  exact ⟨d,hd.1,hd.2,(one_div_le_one_div_of_le (by exact_mod_cast (show (0:ℤ)<gapCap g q+1 by omega))
    (add_le_add_right (by exact_mod_cast cap) 1)).trans_lt gap⟩

def scale (n : ℕ) (f : Input n) := 8*(1+3*CubicPolarChart.mass f)*(CubicPolarChart.cap n f+1)
def bitWidth (S : ℕ) := let D := 2*20^4; (D+1)*(D+S+12)

theorem scale_bits (f : Input n) (rank : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S) :
    scale n f≤(2:ℤ)^bitWidth S := by
  have b := CubicOrdinarySlabHeight.generic_bits (I n) _ (CubicPolarChart.mass_nonneg f) S m
  have idx : Fintype.card (CubicMomentRows.Id n)≤(bound n+1)^n := by
    apply (Fintype.card_subtype_le _).trans; simp
  have base : bound n+1≤20 := by unfold bound; omega
  have ct : Fintype.card (I n)≤2*20^4 := by
    have c := idx.trans ((Nat.pow_le_pow_left base n).trans (Nat.pow_le_pow_right (by decide : 0<20) rank))
    simp only [I,Fintype.card_sum,two_mul]; omega
  have mag : 0≤scale n f := by unfold scale; have := CubicPolarChart.cap_nonneg n f; have := CubicPolarChart.mass_nonneg f; positivity
  change (scale n f).toNat≤_ at b
  have bw := b.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul (Nat.add_le_add_right ct 1) (Nat.add_le_add_right (Nat.add_le_add_right ct S) 12)))
  exact (Int.toNat_of_nonneg mag).symm.trans_le (by exact_mod_cast bw)

/-- On a copositive chart, any negative quadratic coefficient on the
leading zero locus gives an actual small lattice threshold point. -/
theorem small_point (f : Input (n+1)) (rank : n+1≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ u : V (n+1),(∀ i,0≤u i) → 0≤value (part 3 f) u)
    (v : V (n+1)) (hv : v∈box (n+1)) (z : value (part 3 f) v=0) (neg : value (part 2 f) v<0) :
    ∃ y,Hit f y ∧ boundedPoint (bitWidth S) y := by
  let M := CubicPolarChart.mass f
  let G := CubicPolarChart.cap (n+1) f+1
  let T := scale (n+1) f
  have M0 : 0≤M := CubicPolarChart.mass_nonneg _
  have G1 : 1≤G := by dsimp [G]; linarith only [CubicPolarChart.cap_nonneg (n+1) f]
  have T1 : 1≤T := by
    change 1≤8*(1+3*M)*G
    exact one_le_mul_of_one_le_of_one_le (by omega) G1
  obtain ⟨d,D,dz,gap⟩ := negative_minimum f (fun u hu => cop u hu.1) v hv z neg
  have Gr : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have Mr : (0:ℝ)≤M := by exact_mod_cast M0
  have Tr : (1:ℝ)≤T := by exact_mod_cast T1
  have eq : (T:ℝ)=8*(1+3*(M:ℝ))*(G:ℝ) := by simp [T,scale,M,G]
  have sep : 1/(G:ℝ) < -value (part 2 f) d := by simpa only [G,Int.cast_add,Int.cast_one] using gap
  have s := (div_lt_iff₀ Gr).mp sep
  have hq : (T:ℝ)*value (part 2 f) d≤ -(8*(1+3*(M:ℝ))) := by
    rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left s.le (by positivity : 0≤8*(1+3*(M:ℝ)))]
  have t := CubicFloorTaylor.floor_bound f d D cop dz T (by omega)
  let y : Point (n+1) := fun i => ⌊(T:ℝ)*d i⌋
  refine ⟨y,⟨t.1,t.2.2.trans ?_⟩,fun i => (t.2.1 i).trans (scale_bits f rank S m)⟩
  change (M:ℝ)+T*(3*(M:ℝ))+(T:ℝ)^2*value (part 2 f) d≤0
  nlinarith only [mul_le_mul_of_nonneg_left hq (by linarith only [Tr] : (0:ℝ)≤T),
    mul_le_mul_of_nonneg_left Tr Mr,Mr,Tr]

end CubicNegativeQuadraticHeight
