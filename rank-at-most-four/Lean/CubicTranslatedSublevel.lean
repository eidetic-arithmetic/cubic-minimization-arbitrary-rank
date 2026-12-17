import CubicShiftedJets
import CubicOccupiedSlab

namespace CubicTranslatedSublevel
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicCompactInequality CubicChartWitness CubicShiftedJets CubicZeroFaceGap CubicRealSublevel
variable {n : ℕ}

private theorem compact_shell (n : ℕ) : IsCompact {x : V n | Shell x} := by
  have eq : {x : V n | Shell x}=box n ∩ ⋃ i : Fin n,{x : V n | x i=1} := by ext x; simp [Shell]
  rw [eq]; exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const))

/-- Positivity of the quadratic coefficient at all normalized leading
zeros makes each entire real threshold sublevel bounded. -/
theorem bounded (f : Input n) (cop : ∀ x : V n,(∀ i,0≤x i) → 0≤value (part 3 f) x)
    (positive : ∀ x : V n,Shell x → value (part 3 f) x=0 → 0 < value (part 2 f) x) : Bounded f := by
  classical
  by_cases empty : IsEmpty (Fin n)
  · exact ⟨0,fun _ _ _ i => empty.false i |>.elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  let C := value (part 3 f)
  let Q := value (part 2 f)
  let M := (CubicPolarChart.mass f:ℝ)+1
  have m0 : 0≤(CubicPolarChart.mass f:ℝ) := by exact_mod_cast CubicPolarChart.mass_nonneg f
  have m : 0<M := by dsimp [M]; linarith
  have cn : Continuous (fun x => max (C x) (Q x)) := (continuous_eval ..).max (continuous_eval ..)
  have ones : Shell (1 : V n) := ⟨⟨zero_le_one,le_rfl⟩,i₀,rfl⟩
  obtain ⟨a,ha,best⟩ := (compact_shell n).exists_isMinOn ⟨1,ones⟩ cn.continuousOn
  let e := max (C a) (Q a)
  have ep : 0<e := by
    have h := cop a ha.1.1
    rcases h.eq_or_lt with z|p
    · exact (positive a ha z.symm).trans_le (le_max_right ..)
    · exact p.trans_le (le_max_left ..)
  let B := max 1 ((3*M+1)/e)
  refine ⟨B,?_⟩
  intro x nn low i
  obtain ⟨j,_,great⟩ := Finset.exists_max_image Finset.univ x ⟨i,Finset.mem_univ _⟩
  let R := x j
  have largest (k) : x k≤R := great k (Finset.mem_univ _)
  apply (largest i).trans; by_contra! far
  have r1 : 1≤R := (le_max_left ..).trans far.le
  have rp := zero_lt_one.trans_le r1
  let u : V n := fun k => x k/R
  have H : Shell u := ⟨⟨fun k => div_nonneg (nn k) rp.le,fun k => (div_le_one rp).mpr (largest k)⟩,j,div_self rp.ne'⟩
  have z (k : ℕ) : -M≤value (part k f) u := by
    have bound := (abs_le.mp (value_bound (part k f) u H.1)).1
    have larger : (CubicPolarChart.mass (part k f):ℝ)≤CubicPolarChart.mass f := by exact_mod_cast mass_part k f
    dsimp [M]; linarith
  have large : 3*M+1<R*e := (div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt far)
  have large' : 2*M<R*(R*C u+Q u) := by
    have h : e ≤ max (C u) (Q u) := best H
    rcases le_max_iff.mp h with c|q
    · have ge := mul_le_mul_of_nonneg_left c rp.le
      have b : 2*M<R*C u+Q u := by have qlow : -M≤Q u := z 2; linarith
      exact b.trans_le (le_mul_of_one_le_left (by linarith : 0≤R*C u+Q u) r1)
    · have zc := mul_nonneg rp.le (cop u H.1.1)
      have h : e≤R*C u+Q u := by change 0≤R*C u at zc; linarith
      exact (by linarith : 2*M<R*e).trans_le (mul_le_mul_of_nonneg_left h rp.le)
  have e1 : M<R*(R*C u+Q u)+value (part 1 f) u := by linarith only [large',z 1]
  have e2 := e1.trans_le (le_mul_of_one_le_left (by linarith : 0≤R*(R*C u+Q u)+value (part 1 f) u) r1)
  have back (k) : R*u k=x k := by dsimp [u]; field_simp
  have scale := scale_value f u R
  simp only [back] at scale
  change value f x=R^3*C u+R^2*Q u+_+_ at scale
  nlinarith only [scale,e2,z 0,low]

def Regular (f : Input n) : Prop :=
  ∀ v : V n,Shell v → value (part 3 f) v=0 → value (inward f) v=0 → 0 < value (part 2 f) v

def amount (f : Input n) := shiftSize n (3*CubicPolarChart.mass f)

theorem shifted_bounded (f : Input n) (cop : ∀ x : V n,(∀ i,0≤x i) → 0≤value (part 3 f) x)
    (reg : Regular f) : Bounded (translate (amount f) f) := by
  let M := 3*CubicPolarChart.mass f
  have m := CubicPolarChart.mass_nonneg f
  apply bounded
  · intro x h; rw [(translated_parts _ _ x).1]; exact cop x h
  · intro x hx z
    rw [(translated_parts _ _ x).1] at z
    rw [(translated_parts _ _ x).2]; push_cast
    obtain ⟨box,j,one⟩ := hx
    apply shift_positive (part 3 f) (part 2 f) (inward f) M ((mass_part ..).trans (by dsimp [M]; omega))
      ((mass_part ..).trans (by dsimp [M]; omega)) (mass_inward f) j x box one z
    · intro u cube _ h; exact inward_nonneg f u cube.1 h cop
    · intro u cube uj; exact reg u ⟨cube,j,uj⟩


def sides (S : ℕ) := shiftBits (S+2)
def interiorBits (S : ℕ) := CubicRealSublevel.bitWidth (3*(sides S+1)+S)
def pointBits (S : ℕ) := sides S+interiorBits S+1

theorem widths_linear (S : ℕ) : pointBits S≤pointBits 1*(S+1) := by
  simp only [pointBits,interiorBits,sides,shiftBits,CubicRealSublevel.bitWidth]
  let D := CubicRealSublevel.dimensionBound
  nlinarith only [Nat.zero_le S,Nat.zero_le (D*S),Nat.zero_le ((D^2)*S),Nat.zero_le ((D^3)*S),Nat.zero_le (D^4*S)]

private theorem pow_sum (a b : ℕ) : (2:ℝ)^a+2^b≤2^(a+b+1) := by
  have h1 : (2:ℝ)^a≤2^(a+b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2:ℝ)^b≤2^(a+b) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ]; linarith

/-- Every feasible point for a regular second-order chart either has a
small coordinate or is itself a polynomial-bit point. -/
theorem local_reduction (f : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (cop : ∀ x : V n,(∀ i,0≤x i) → 0≤value (part 3 f) x) (reg : Regular f)
    (x : V n) (nn : ∀ i,0≤x i) (low : value f x≤0) :
    (∀ i,x i≤(2:ℝ)^pointBits S) ∨ ∃ j,x j≤(2:ℝ)^sides S := by
  cases n with
  | zero => exact Or.inl (fun i => i.elim0)
  | succ n =>
    let B := amount f
    have m0 := CubicPolarChart.mass_nonneg f
    have s : 3*CubicPolarChart.mass f≤(2:ℤ)^(S+2) := by rw [pow_add]; norm_num; linarith only [m,show 0≤(2:ℤ)^S by positivity]
    have b : B≤2^sides S := shift_bits n (by omega) _ (by omega) _ s
    have bz : (B:ℤ)≤(2:ℤ)^sides S := by exact_mod_cast b
    have br : (B:ℝ)≤(2:ℝ)^sides S := by exact_mod_cast bz
    by_cases thin : ∃ j,x j<(B:ℝ)
    · obtain ⟨j,h⟩ := thin; exact Or.inr ⟨j,h.le.trans br⟩
    push_neg at thin
    have mass := mass_translate (B:ℤ) (Int.natCast_nonneg _) f
    have U : (B:ℤ)+1≤(2:ℤ)^(sides S+1) := by
      rw [pow_succ]; have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=sides S); omega
    have product := mul_le_mul (pow_le_pow_left₀ (add_nonneg (Int.natCast_nonneg B) zero_le_one) U 3) m m0 (pow_nonneg (pow_nonneg (by decide : (0:ℤ)≤2) _) 3)
    rw [←pow_mul,←pow_add,Nat.mul_comm (sides S+1) 3] at product
    let y : V (n+1) := fun i => x i-B
    have eq : (fun i => y i+(B:ℤ))=x := by funext i; simp [y]
    have sub : value (translate (B:ℤ) f) y≤0 := by rw [translate_value,eq]; exact low
    have bound := bounded_bits (translate (B:ℤ) f) r _ (mass.trans product) (shifted_bounded f cop reg) y
      (fun i => sub_nonneg.mpr (thin i)) sub
    left; intro i
    have h : x i-B≤(2:ℝ)^interiorBits S := bound i
    exact (by linarith only [h,br] : x i≤(2:ℝ)^sides S+2^interiorBits S).trans (pow_sum ..)

end CubicTranslatedSublevel
