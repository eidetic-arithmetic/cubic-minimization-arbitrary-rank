import CubicScalarJetHeight
import CubicShortScalarShear
namespace CubicScalarSlabHeight
open CubicPolyhedra CubicIntegerJets CubicScalarJetHeight CubicScalarDifference TernarySlices CubicShortKernel
open CubicEssentialContact CubicScalarNormFacet CubicSingularJoins

def width (S : ℕ) := CubicScalarJetHeight.fieldBits S (CubicRadicalHeight.rayBits S)+CubicRadicalHeight.rayBits S+4

theorem compare (k : Fin 4) (A c : ℤ) (b y : Point 4) (T : ℕ) (ap : 0<A)
    (cs : |c|≤(2:ℤ)^T) (bs : ∀ i,|b i|≤(2:ℤ)^T) (yn : nonneg y)
    (favorable : ∀ i,i≠k → 0≤b i) (large : 8*(2:ℤ)^T≤y k) :
    0≤A*((y k)^2-y k)+2*(c+pair b y) := by
  let H : ℤ := 2^T
  have one : 1≤H := one_le_pow₀ (by decide)
  have step : 0≤y k*(y k-1) := mul_nonneg (yn k) (by omega)
  have bmin : -H*y k≤b k*y k := mul_le_mul_of_nonneg_right (abs_le.mp (bs k)).1 (yn k)
  have all : b k*y k≤pair b y := by
    unfold pair; rw [←Finset.add_sum_erase Finset.univ (fun i => b i*y i) (Finset.mem_univ k)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi => mul_nonneg (favorable i (Finset.mem_erase.mp hi).1) (yn i)))
  have pos : 1≤A := by omega
  have lt : 2*H+2≤y k := by change 8*H≤y k at large; omega
  have bound := mul_nonneg (yn k) (sub_nonneg.mpr lt)
  have big := mul_nonneg (sub_nonneg.mpr pos) step
  have cc : -H≤c := (abs_le.mp cs).1
  nlinarith only [bound,big,lt,cc,bmin,all]

theorem descent (g : Input 4) (k : Fin 4) (s : Point 4) (a : ℚ) (p : TernaryQuadratic.Aff 4)
    (data : DifferenceData (objective g) k s a p) (S R : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S)
    (sb : ∀ i,|s i|≤(2:ℤ)^R)
    (sign : ∀ i,i≠k → back g s 0≤back g s (axisZ i)) (x : Point 4) (xn : nonneg x) :
    ∃ y,nonneg y ∧ evalZ g y≤evalZ g x ∧ ∃ i,y i≤(2:ℤ)^(fieldBits S R+R+4) := by
  let T := fieldBits S R
  let U := T+R+4
  obtain ⟨ap,formula⟩ := interpolate g k s a p data
  obtain ⟨cs,bs,_⟩ := sizes g s k S R m sb
  have v (i) : |s i|≤(2:ℤ)^U := (sb i).trans (pow_le_pow_right₀ (by decide) (by dsimp only [U]; omega))
  have lim : 8*(2:ℤ)^T≤2^U := by
    calc _ = (2:ℤ)^(T+3) := by rw [pow_add]; ring
         _ ≤ _ := pow_le_pow_right₀ (by decide) (by dsimp only [U]; omega)
  by_cases sm : ∃ i,x i≤(2:ℤ)^U
  · exact ⟨x,xn,le_rfl,sm⟩
  · push_neg at sm
    have ok (i) : 0≤(x-s) i := by change 0≤x i-s i; have := (le_abs_self (s i)).trans (v i); have := sm i; omega
    have cmp := compare k _ _ _ x T ap cs bs xn (fun i ne => sub_nonneg.mpr (sign i ne)) (lim.trans (sm k).le)
    rw [←formula x] at cmp
    have less : evalZ g (x-s)≤evalZ g x := by dsimp [back] at cmp; omega
    obtain ⟨y,hy,cost,h⟩ := descent g k s a p data S R m sb sign (x-s) ok
    exact ⟨y,hy,cost.trans less,h⟩
termination_by (x k).toNat
decreasing_by
  have a1 := xn k; have a2 := ok k; have pos := data.1
  change 0≤x k-s k at a2; change (x k-s k).toNat<(x k).toNat; omega
end CubicScalarSlabHeight
