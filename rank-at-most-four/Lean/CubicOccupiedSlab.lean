import CubicRawBoundedThreshold
import CubicOrdinarySlabHeight

namespace CubicOccupiedSlab
open CubicPolyhedra IntegerMonoidCover CubicOrthantReduction RationalProjection
open CubicDeformedBox CubicIntegerJets CubicIntegralChart CubicRawRegularThreshold
open CubicRawWitnessBudget CubicRawRayWitness CubicSupportedHeight CubicSingularJoins
open scoped BigOperators
variable {n k : ℕ}

/-- Bounds on a feasible cell checked directly against the original H-input. -/
def Fits (A : List (Inequality n)) (c : Cell n) (W : ℕ) : Prop :=
  inPoly A (rational c.anchor) ∧ (∀ v∈c.rays,inRec A (rational v)) ∧
  (∀ i,|c.anchor i|≤(2:ℤ)^W) ∧ (∀ j i,|(c.rays.get j) i|≤(2:ℤ)^W)

private theorem ofFn_sum (a : Point n) (v : Fin k → Point n) (u : Fin k → ℕ) (i : Fin n) :
    param a (List.ofFn v) (fun j => u (Fin.cast (List.length_ofFn ..) j)) i=a i+∑ j,(u j:ℤ)*v j i := by
  rw [param_sum]; congr 1
  apply (Finset.sum_equiv (finCongr (List.length_ofFn ..)) (by simp) _)
  intro j _; simp [List.get_eq_getElem]; exact Or.inl rfl

/-- Fix one small occupied coordinate. The remaining coefficients stay
free, even when the original occupied point has arbitrarily large height. -/
theorem delete (A : List (Inequality n)) (c : Cell n) (W B : ℕ) (fit : Fits A c W)
    (u : Fin c.rays.length → ℕ) (j : Fin c.rays.length) (small : (u j:ℤ)≤(2:ℤ)^B) :
    ∃ (b : Cell n) (v : Fin b.rays.length → ℕ),b.rays.length+1=c.rays.length ∧
      Fits A b (W+B+1) ∧ param b.anchor b.rays v=param c.anchor c.rays u := by
  rcases c with ⟨a,ls⟩
  cases ls with
  | nil => exact j.elim0
  | cons h ls =>
    obtain ⟨ha,hr,ab,rb⟩ := fit
    let g : Fin (ls.length+1) → Point n := (h::ls).get
    let z : Point n := fun i => a i+(u j:ℤ)*g j i
    let kept := fun l : Fin ls.length => g (j.succAbove l)
    let v := fun l : Fin ls.length => u (j.succAbove l)
    let b : Cell n := ⟨z,List.ofFn kept⟩
    let t := fun l : Fin b.rays.length => v (Fin.cast (List.length_ofFn ..) l)
    have eqOne : param a (h::ls) (fun l => if l=j then u j else 0)=z := by
      funext i; rw [param_sum]; simp [z,g,ite_mul,Finset.sum_ite_eq',apply_ite]
    have hz := CubicCellBitBounds.chart_feasible A (⟨a,h::ls⟩ : Cell n) ha hr (fun l => if l=j then u j else 0)
    change inPoly A (rational (param a (h::ls) _)) at hz
    rw [eqOne] at hz
    have size : (2:ℤ)^W≤(2:ℤ)^(W+B+1) := pow_le_pow_right₀ (by decide) (by omega)
    refine ⟨b,t,by simp [b],⟨hz,?_,?_,?_⟩,?_⟩
    · intro v hv
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hv
      exact hr _ (List.get_mem _ _)
    · intro i
      change |a i+(u j:ℤ)*g j i|≤_
      have pr := mul_le_mul small (rb j i) (abs_nonneg _) (by positivity)
      have one := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=B)
      have base : (2:ℤ)^W≤2^B*2^W := by simpa using mul_le_mul_of_nonneg_right one (by positivity : (0:ℤ)≤2^W)
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),pow_succ,pow_add]
      change (u j:ℤ)*|g j i|≤_ at pr
      nlinarith only [ab i,pr,base]
    · intro l i
      change |(List.ofFn kept).get l i|≤_
      simp only [List.get_eq_getElem,List.getElem_ofFn]
      exact (rb _ i).trans size
    · funext i
      change param z (List.ofFn kept) _ i=param a (h::ls) u i
      rw [ofFn_sum z kept v,param_sum]
      have split := Fin.sum_univ_succAbove (fun l : Fin (ls.length+1) => (u l:ℤ)*g l i) (show Fin (ls.length+1) from j)
      change _=a i+∑ l : Fin (ls.length+1),(u l:ℤ)*g l i
      rw [split]
      simp only [z,kept,g,v]; ring

/-- Geometric hypothesis supplied by the classification of the chart. -/
def Ordinary (f : Input k) : Prop :=
  ∃ (d : V k) (j : Fin k),d∈box k ∧ d j=1 ∧ (∃ i,d i=0) ∧ singular (objective f) d ∧
    (∀ v : V k,(∀ i,0≤v i) → 0≤C f v) ∧ ∀ u : V k,u∉Submodule.span ℝ {d} → 0 < P f u d

theorem small_coordinate (f : Input k) (four : k=4) (ord : Ordinary f) (x : Point k) (nn : TernarySlices.nonneg x) (S : ℕ)
    (mass : CubicPolarChart.mass f≤(2:ℤ)^S) :
    ∃ y : Point k,TernarySlices.nonneg y ∧ evaluate (objective f) y≤evaluate (objective f) x ∧
      ∃ j,y j≤(2:ℤ)^CubicOrdinarySlabHeight.widthBits S := by
  subst k
  obtain ⟨d,j,cube,dj,z,h,cop,o⟩ := ord
  obtain ⟨y,hy,le,j,small⟩ := CubicOrdinarySlabHeight.representative f d cube j dj z h cop o x nn
  have bits := CubicOrdinarySlabHeight.width_bits f S mass
  exact ⟨y,hy,le,j,small.trans (by exact_mod_cast bits)⟩

theorem cell_hit (c : Cell n) (f : Objective n) (t : ℚ) (w : Fin c.rays.length → ℕ) :
    evaluate (objective (chart c f t)) (intPoint w)≤0 ↔ evaluate f (param c.anchor c.rays w)≤t := by
  rw [show objective (chart c f t)=_ from represent c _,pullback_eval,←shifted_iff f t,←correct_eval]
  exact_mod_cast Iff.rfl

def sliceWidth (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  let W := widthFor A f t
  W+CubicOrdinarySlabHeight.widthBits (sizeBound (inputBits A f t) W+1)+1

theorem ordinary_cell (A : List (Inequality n)) (f : Objective n) (t : ℚ) (c : Cell n) (four : c.rays.length=4)
    (s : ShortCell A f t c) (w : Fin c.rays.length → ℕ) (hit : evaluate f (param c.anchor c.rays w)≤t)
    (ord : Ordinary (chart c f t)) :
    ∃ (b : Cell n) (v : Fin b.rays.length → ℕ),b.rays.length=3 ∧ Fits A b (sliceWidth A f t) ∧
      evaluate f (param b.anchor b.rays v)≤t := by
  obtain ⟨a,d,_,ab,rb⟩ := s
  let g := chart c f t
  let S := sizeBound (inputBits A f t) (widthFor A f t)
  have M := mass_bits A f t c _ four.le ab rb
  have strength : CubicPolarChart.mass g≤(2:ℤ)^(S+1) := by rw [(CubicRawBoundedThreshold.parts g 0).2,pow_succ]; linarith only [M.1,M.2]
  obtain ⟨y,nn,le,j,z⟩ := small_coordinate g four ord (intPoint w) (fun i => Int.natCast_nonneg _) (S+1) strength
  let u := fun i => (y i).toNat
  have eu : intPoint u=y := funext (fun i => Int.toNat_of_nonneg (nn i))
  have yu : evaluate f (param c.anchor c.rays u)≤t := by
    apply (cell_hit c f t u).mp; rw [eu]
    exact le.trans ((cell_hit c f t w).mpr hit)
  have size : (u j:ℤ)≤_ := (Int.toNat_of_nonneg (nn j)).trans_le z
  obtain ⟨b,v,count,fit,same⟩ := delete A c _ _ ⟨a,d,ab,rb⟩ u j size
  exact ⟨b,v,by omega,fit,same ▸ yu⟩


theorem slice_polynomial (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : OneRecessionDirection.rank A≤4) :
    sliceWidth A f t≤(2*36^8+40)^2*(inputBits A f t+6)^2 := by
  let L := inputBits A f t
  let T := (L+6)^2
  let D : ℕ := 2*36^8
  have b := width_polynomial A f t r
  change widthFor A f t≤3*T at b
  have big : L≤T := by dsimp [T]; nlinarith
  have one : 1≤T := by dsimp [T]; nlinarith
  change widthFor A f t+(D+1)*(D+(2*L+3*widthFor A f t+7+1)+12)+1≤(D+40)^2*T
  have z := Nat.mul_le_mul_left (D+1) (Nat.add_le_add (Nat.mul_le_mul_left 2 big) (Nat.mul_le_mul_left 3 b))
  nlinarith only [z,b,Nat.mul_le_mul_left ((D+1)*(D+20)+1) one]

/-- Ordinary boundary escape in a four-ray chart always reduces the actual
raw yes-instance to a polynomial-bit occupied feasible three-ray cell. -/
theorem raw_reduction (A : List (Inequality n)) (f : Objective n) (t : ℚ) (r : OneRecessionDirection.rank A≤4)
    (yes : ∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) :
    CubicRawBoundedThreshold.PointAccepted A f t ∨
    (∃ (b : Cell n) (v : Fin b.rays.length → ℕ),b.rays.length≤3 ∧ Fits A b (sliceWidth A f t) ∧ evaluate f (param b.anchor b.rays v)≤t) ∨
    ∃ (c : Cell n) (w : Fin c.rays.length → ℕ),c.rays.length=4 ∧ ShortCell A f t c ∧ evaluate f (param c.anchor c.rays w)≤t ∧
      (∀ x∈box c.rays.length,0≤eval (high (chart c f t)) x) ∧ (∃ x,CubicChartWitness.Shell x ∧ eval (high (chart c f t)) x=0) ∧
      ¬CubicRealSublevel.Bounded (chart c f t) ∧ ¬Ordinary (chart c f t) := by
  classical
  rcases CubicRawBoundedThreshold.raw_dichotomy A f t r yes with done|⟨c,w,s,hit,nn,z,unb⟩
  · exact Or.inl done
  right
  by_cases low : c.rays.length≤3
  · obtain ⟨a,d,h,ab,rb⟩ := s
    have big : widthFor A f t≤sliceWidth A f t := by dsimp [sliceWidth]; omega
    have b : (2:ℤ)^widthFor A f t≤2^sliceWidth A f t := pow_le_pow_right₀ (by decide) big
    exact Or.inl ⟨c,w,low,⟨a,d,fun i => (ab i).trans b,fun j i => (rb j i).trans b⟩,hit⟩
  have size := s.2.2.1.trans r
  have four : c.rays.length=4 := by omega
  by_cases ord : Ordinary (chart c f t)
  · obtain ⟨b,v,count,fit,e⟩ := ordinary_cell A f t c four s w hit ord
    exact Or.inl ⟨b,v,count.le,fit,e⟩
  · exact Or.inr ⟨c,w,four,s,hit,nn,z,unb,ord⟩

end CubicOccupiedSlab
