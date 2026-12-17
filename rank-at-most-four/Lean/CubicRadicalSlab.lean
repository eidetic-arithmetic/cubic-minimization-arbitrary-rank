import CubicAffineDifferenceHeight
import CubicRadicalHeight
namespace CubicRadicalSlab
open CubicPolyhedra OneRecessionDirection RationalProjection TernarySlices CubicIntegerJets CubicRadicalKernel CubicIntegerDifference
open CubicAffineDifferenceHeight CubicFiberReduction CubicDifferences TernaryLineDescent IntegerLineOptimizer

variable {n : ℕ}

theorem fiber (f : Input n) (v : Point n) (pos : ∃ i,0<v i) (ker : InKernel (objective f) (rational v))
    (nc : nonneg v → ¬CubicConcaveDirection.Concave f v) (x : Point n) (hx : nonneg x) :
    ∃ y,nonneg y ∧ evaluate (objective f) y≤evaluate (objective f) x ∧
      (Covered (faces v) y ∨ (0<CubicAffineDifferenceHeight.pair (normal f v) v ∧
        0≤evalZ (diff f v) y ∧ evalZ (diff f v) y≤CubicAffineDifferenceHeight.pair (normal f v) v)) := by
  let a := normal f v
  let d := CubicAffineDifferenceHeight.pair a v
  let b := constant f v
  have step (y : Point n) : evalZ (diff f v) (y+v)=evalZ (diff f v) y+d := by
    rw [affine f v ker,affine f v ker]
    simp [d,a,CubicAffineDifferenceHeight.pair,CubicShortKernel.pair,mul_add,Finset.sum_add_distrib,add_assoc]
  have castD (y : Point n) : (evalZ (diff f v) y:ℚ)=evaluate (delta (objective f) v) y := by rw [correct_eval,represents]
  by_cases neg : ∃ i,v i<0
  · obtain ⟨y,hy,cost,h|⟨s,t⟩⟩ := inner_or_face (objective f) hx ⟨pos,neg⟩
    · exact ⟨y,hy,cost,Or.inl h⟩
    · rw [←castD] at s t
      have lo : 0≤evalZ (diff f v) y := by exact_mod_cast s
      have hi : evalZ (diff f v) (y-v)<0 := by exact_mod_cast t
      have hh := step (y-v); rw [sub_add_cancel] at hh
      exact ⟨y,hy,cost,Or.inr ⟨(by omega : 0<d),lo,(by omega : _≤d)⟩⟩
  · push_neg at neg
    have nz : v≠0 := by rintro rfl; simp at pos
    have positive : 0<d := by
      by_contra! no
      exact nc neg (fun y _ => by rw [step]; omega)
    have formula (y : Point n) (k : ℕ) : evaluate (objective f) (line y v (k+1:ℕ))-evaluate (objective f) (line y v k)=
        ((b:ℚ)+dot (rational a) (rational y))+(k:ℚ)*(d:ℚ) := by
      rw [ray_succ,←delta_eval,rational_affine f v ker,ray_dot,pair_cast]; dsimp only [b,a]; ring
    obtain ⟨y,hy,m,rfl⟩ := TernaryLineDescent.split nz neg hx
    obtain ⟨k,hmin,hk|hk⟩ := sequence_min (fun k : ℕ => evaluate (objective f) (line y v k)) (d:ℚ) _ (by exact_mod_cast positive) (formula y)
    · subst k; exact ⟨y,((faces_spec ..).mp hy).1,by simpa using hmin m,Or.inl hy⟩
    · let z := line y v (k:ℤ)
      have eq : (evalZ (diff f v) z:ℚ)=((b:ℚ)+dot (rational a) (rational y))+(k:ℚ)*(d:ℚ) := by
        rw [castD,rational_affine f v ker,ray_dot,pair_cast]; dsimp only [b,a]; ring
      rw [←eq] at hk
      refine ⟨z,ray_nonneg ((faces_spec ..).mp hy).1 neg k,hmin m,Or.inr ⟨positive,?_,?_⟩⟩
      · exact_mod_cast hk.1
      · exact_mod_cast hk.2

def sliceBits (S : ℕ) := bits S (CubicRadicalHeight.rayBits S)+CubicRadicalHeight.rayBits S+5

theorem slice (f : Input n) (r : n≤4) (S : ℕ) (m : CubicPolarChart.mass f≤(2:ℤ)^S)
    (rad : ∃ v : Point n,v≠0 ∧ InKernel (objective f) (rational v))
    (exc : ¬CubicExactCriticalChart.ShortDirection f (CubicShortConeDirection.multiplier*(S+1)))
    (x : Point n) (hx : nonneg x) :
    ∃ (a : Point n) (h : ℤ) (y : Point n),a≠0 ∧ (∀ i,|a i|≤(2:ℤ)^sliceBits S) ∧ |h|≤(2:ℤ)^sliceBits S ∧
      inPoly (slab (rational a) h h (orthant n)) (rational y) ∧ evaluate (objective f) y≤evaluate (objective f) x := by
  let R := CubicRadicalHeight.rayBits S
  let T := bits S R
  obtain ⟨v,pos,ker,vB⟩ := CubicRadicalHeight.small f r S m rad
  have nz : v≠0 := by rintro rfl; simp at pos
  have RB : R≤CubicShortConeDirection.multiplier*(S+1) := by
    dsimp [R,CubicRadicalHeight.rayBits,CubicShortConeDirection.multiplier,CubicLexRationalHeight.growth]; omega
  have nc (nn : nonneg v) : ¬CubicConcaveDirection.Concave f v := fun hc => exc
    ⟨v,nz,nn,fun i => (vB i).trans (pow_le_pow_right₀ (by decide) RB),hc⟩
  obtain ⟨y,hy,cost,alt⟩ := fiber f v pos ker nc x hx
  have grow {u w : ℕ} (h : u≤w) : (2:ℤ)^u≤2^w := pow_le_pow_right₀ (by decide) h
  rcases alt with face|⟨dpos,lo,hi⟩
  · obtain ⟨_,i,hit⟩ := (faces_spec ..).mp face; rw [Int.natCast_natAbs] at hit
    have eq : rational (axisZ i)=axis i := by ext j; by_cases k : j=i <;> simp [rational,axisZ,axis,k]
    refine ⟨axisZ i,y i,y,fun h => ?_,fun j => ?_,?_,?_,cost⟩
    · have z := congrFun h i; simp [axisZ] at z
    · have h1 : |axisZ i j|≤1 := by by_cases k : j=i <;> simp [axisZ,k]
      exact h1.trans (one_le_pow₀ (by decide))
    · rw [abs_of_nonneg (hy i)]
      exact hit.le.trans ((vB i).trans (grow (by unfold sliceBits; omega)))
    · rw [eq]; apply (slab_spec ..).mpr; rw [axis_eval]; exact ⟨⟨le_rfl,le_rfl⟩,(orthant_spec _).mpr hy⟩
  · let a := normal f v
    let h := CubicAffineDifferenceHeight.pair a y
    let d := CubicAffineDifferenceHeight.pair a v
    have ne : a≠0 := by intro z; change 0<CubicAffineDifferenceHeight.pair a v at dpos; simp [z,CubicAffineDifferenceHeight.pair,CubicShortKernel.pair] at dpos
    obtain ⟨bB,aB⟩ := sizes f v S R m vB
    have dB := pair_bound r a v (T+1) R aB vB
    have hB : |h|≤(2:ℤ)^sliceBits S := by
      have ev := affine f v ker y
      change evalZ (diff f v) y=constant f v+h at ev
      change evalZ (diff f v) y≤d at hi
      change |d|≤(2:ℤ)^(T+1+R+2) at dB
      have bz : |constant f v|≤(2:ℤ)^(T+R+3) := bB.trans (grow (by dsimp only [T]; omega))
      have exponents : T+1+R+2=T+R+3 := by omega
      rw [exponents] at dB
      have dz : d≤(2:ℤ)^(T+R+3) := (le_abs_self d).trans dB
      rw [abs_le] at bz ⊢
      have pow : (2:ℤ)^(T+R+3)+2^(T+R+3)≤2^sliceBits S := by
        calc _ = (2:ℤ)^((T+R+3)+1) := by rw [pow_succ]; ring
             _ ≤ _ := grow (by unfold sliceBits; dsimp only [R,T]; omega)
      omega
    refine ⟨a,h,y,ne,fun i => (aB i).trans (grow (by unfold sliceBits; dsimp only [T,R]; omega)),hB,?_,cost⟩
    apply (slab_spec ..).mpr; rw [←pair_cast]; exact ⟨⟨le_rfl,le_rfl⟩,(orthant_spec _).mpr hy⟩
end CubicRadicalSlab
