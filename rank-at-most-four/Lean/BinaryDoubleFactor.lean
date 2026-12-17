import BinaryRationalRay

/-! Classification and recognition of the binary leading forms with an
interior critical ray on the nonnegative quadrant. -/
namespace BinaryDoubleFactor
open BinaryCriticalRays IntegerLineOptimizer

structure Data where
  q : ℚ
  s : ℚ
  t : ℚ
deriving DecidableEq, Repr

def Data.leading (d : Data) : RatCubic :=
  ⟨d.t,d.s-2*d.q*d.t,d.q^2*d.t-2*d.q*d.s,d.q^2*d.s⟩

def Data.valid (d : Data) : Prop := 0<d.q ∧ 0≤d.s ∧ 0≤d.t ∧ 0<d.s+d.t
instance (d : Data) : Decidable d.valid := by unfold Data.valid; infer_instance

theorem Data.factorQ (d : Data) (x y : ℚ) :
    formQ d.leading x y=(y-d.q*x)^2*(d.s*x+d.t*y) := by
  simp only [formQ,cubic,Data.leading]; ring

theorem Data.factor (d : Data) (x y : ℝ) :
    form d.leading x y=(y-d.q*x)^2*((d.s:ℝ)*x+d.t*y) := by
  simp [form,cubic,Data.leading]; ring

def InteriorZero (p : RatCubic) : Prop := ∃ x y : ℝ, 0<x ∧ 0<y ∧ form p x y=0

theorem Data.classifies (d : Data) (hd : d.valid) :
    Nonzero d.leading ∧ Copositive d.leading ∧ InteriorZero d.leading := by
  obtain ⟨hq,hs,ht,hst⟩ := hd
  refine ⟨?_,?_,1,d.q,by norm_num,by exact_mod_cast hq,?_⟩
  · by_cases hz : d.t=0
    · exact Or.inr (Or.inl (by simpa [Data.leading,hz] using (show d.s≠0 by linarith)))
    · exact Or.inl hz
  · intro x y hx hy
    rw [d.factor]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by exact_mod_cast hs) hx)
      (mul_nonneg (by exact_mod_cast ht) hy))
  · simp [d.factor]

/-- At a positive zero, the profile and its derivative vanish. The double
root is the rational number supplied by the existing critical-ray algorithm. -/
theorem classification (p : RatCubic) (hn : Nonzero p) (hp : Copositive p) (hz : InteriorZero p) :
    ∃ d : Data, repeatedSlope p=some d.q ∧ d.valid ∧ p=d.leading := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hz
  let r := y/x
  have hr : 0<r := div_pos hy hx
  have hv : form p 1 r=0 := by
    have e := homogeneous p x 1 r
    rw [mul_one,show x*r=y by dsimp [r]; field_simp,hxy] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hx.ne')
  obtain ⟨q,hq,hqr⟩ := interior_slope p hn hp hr hv
  have hqpos : 0<q := by exact_mod_cast (show (0:ℝ)<q by rwa [hqr])
  have hloc : IsLocalMin (form p 1) r := by
    filter_upwards [lt_mem_nhds hr] with z h
    exact hv.le.trans (hp 1 z (by norm_num) h.le)
  have der := hloc.hasDerivAt_eq_zero (profile_derivative p r)
  have hder : 3*p.a*q^2+2*p.b*q+p.c=0 := by rw [← hqr] at der; exact_mod_cast der
  have val : p.a*q^3+p.b*q^2+p.c*q+p.d=0 := by
    rw [← hqr] at hv
    simp [form,cubic] at hv
    exact_mod_cast hv
  let s := p.b+2*q*p.a
  have hc : p.c=q^2*p.a-2*q*s := by dsimp [s]; linear_combination hder
  have hd : p.d=q^2*s := by dsimp [s]; linear_combination val-q*hder
  let d : Data := ⟨q,s,p.a⟩
  have he : p=d.leading := by
    rcases p with ⟨a,b,c,e⟩
    change RatCubic.mk a b c e = ⟨a,s-2*q*a,q^2*a-2*q*s,q^2*s⟩
    congr 1
    · dsimp [s]; ring
  have ha : 0≤p.a := by
    have h := hp 0 1 (by norm_num) (by norm_num)
    simp [form,cubic] at h
    exact_mod_cast h
  have hconst : 0≤p.d := by
    have h := hp 1 0 (by norm_num) (by norm_num)
    simp [form,cubic] at h
    exact_mod_cast h
  have hs : 0≤s := nonneg_of_mul_nonneg_right (hd ▸ hconst) (sq_pos_of_pos hqpos)
  have hst : 0<s+p.a := by
    by_contra h
    have hle : s+p.a≤0 := le_of_not_gt h
    have h₁ : s=0 := le_antisymm (by linarith only [hle,ha]) hs
    have h₂ : p.a=0 := le_antisymm (by linarith only [hle,hs]) ha
    have hb : p.b=0 := by simpa [s,h₂] using h₁
    have hc0 : p.c=0 := by simpa [h₂,h₁] using hc
    have hd0 : p.d=0 := by simpa [h₁] using hd
    exact (show ¬Nonzero p by simp [Nonzero,h₂,hb,hc0,hd0]) hn
  exact ⟨d,hq,⟨hqpos,hs,ha,hst⟩,he⟩

def recognize (p : RatCubic) : Option Data := do
  let q ← repeatedSlope p
  let d : Data := ⟨q,p.b+2*q*p.a,p.a⟩
  if d.valid ∧ p=d.leading then some d else none

theorem recognize_sound (p : RatCubic) {d : Data} (hd : recognize p=some d) :
    d.valid ∧ p=d.leading := by
  cases hq : repeatedSlope p with
  | none => simp [recognize,hq] at hd
  | some q =>
    simp only [recognize,hq,Option.bind_some] at hd
    change (if _ ∧ _ then some _ else none)=some d at hd
    split at hd
    · cases hd; assumption
    · contradiction

theorem recognize_complete (p : RatCubic) (hn : Nonzero p) (hp : Copositive p)
    (hz : InteriorZero p) : ∃ d, recognize p=some d := by
  obtain ⟨d,hq,hv,he⟩ := classification p hn hp hz
  have h : (⟨d.q,p.b+2*d.q*p.a,p.a⟩ : Data)=d := by
    rw [he]; cases d; simp [Data.leading]
  refine ⟨d,?_⟩
  simp [recognize,hq,h,hv,he.symm]

theorem recognize_iff (p : RatCubic) :
    (∃ d, recognize p=some d) ↔ Nonzero p ∧ Copositive p ∧ InteriorZero p := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨hv,rfl⟩ := recognize_sound p hd
    exact d.classifies hv
  · rintro ⟨hn,hp,hz⟩; exact recognize_complete p hn hp hz

open CubicPolyhedra BinaryCubicEncoding BinaryDegenerateMinimum

theorem solve_factor (f : Objective 2) (d : Data) (hv : d.valid) (he : (collect f).leading=d.leading) :
    Correct (fun z => evaluate f (point z)) (fun _ => True)
      (slopeSolve f d.q.den d.q.num.toNat) := by
  obtain ⟨hq,hs,ht,hst⟩ := hv
  have hn := Rat.num_pos.mpr hq
  have hB : 0<d.q.num.toNat := by omega
  have hA : 0<(d.q.den:ℚ) := by exact_mod_cast d.q.den_pos
  have hn' : (d.q.num.toNat:ℚ)=(d.q.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hB' : (d.q.num.toNat:ℚ)=d.q*(d.q.den:ℚ) := by
    rw [hn']; exact (div_eq_iff hA.ne').mp d.q.num_div_den
  apply rational_double_ray f _ _ d.q.den_pos hB (d.s/(d.q.den:ℚ)^2) (d.t/(d.q.den:ℚ)^2)
    (div_nonneg hs (sq_nonneg _)) (div_nonneg ht (sq_nonneg _))
  · rw [← add_div]; exact div_pos hst (sq_pos_of_pos hA)
  · rw [he,hB']
    unfold Data.leading
    congr 1 <;> field_simp [hA.ne'] <;> simp only [(div_eq_iff hA.ne').mp d.q.num_div_den] <;> ring

def checkedSolve (f : Objective 2) : Option (Answer (ℕ × ℕ)) :=
  (recognize (collect f).leading).map (fun d => slopeSolve f d.q.den d.q.num.toNat)

theorem checkedSolve_sound (f : Objective 2) {a : Answer (ℕ × ℕ)} (h : checkedSolve f=some a) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) a := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hv,he⟩ := recognize_sound _ hd
  exact solve_factor f d hv he

/-- Original sparse cubic, arbitrary lower coefficients, interior zero of
the homogeneous leading form. Both the ray and its factor are recovered. -/
theorem checkedSolve_complete (f : Objective 2) (hn : Nonzero (collect f).leading)
    (hp : Copositive (collect f).leading) (hz : InteriorZero (collect f).leading) :
    ∃ a, checkedSolve f=some a ∧ Correct (fun z => evaluate f (point z)) (fun _ => True) a := by
  obtain ⟨d,hd⟩ := recognize_complete _ hn hp hz
  have hs : checkedSolve f=some (slopeSolve f d.q.den d.q.num.toNat) := by simp [checkedSolve,hd]
  exact ⟨_,hs,checkedSolve_sound f hs⟩

end BinaryDoubleFactor
