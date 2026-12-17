import IntegerLineOptimizer
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! An explicit rational list of every zero ray of a nonzero rational binary
cubic copositive on the closed quadrant. The double-root formula treats a
triple root and degree loss separately. -/
namespace BinaryCriticalRays
open IntegerLineOptimizer

def cubic {R : Type*} [CommRing R] (a b c d x y : R) :=
  a*y^3+b*x*y^2+c*x^2*y+d*x^3

def form (p : RatCubic) (x y : ℝ) : ℝ := cubic (p.a:ℝ) (p.b:ℝ) (p.c:ℝ) (p.d:ℝ) x y
def formQ (p : RatCubic) (x y : ℚ) : ℚ := cubic p.a p.b p.c p.d x y

theorem homogeneous (p : RatCubic) (s x y : ℝ) :
    form p (s*x) (s*y)=s^3*form p x y := by simp only [form,cubic]; ring

theorem cast_form (p : RatCubic) (x y : ℚ) : (formQ p x y : ℝ)=form p x y := by
  simp [formQ,form,cubic]

def Nonzero (p : RatCubic) := p.a≠0 ∨ p.b≠0 ∨ p.c≠0 ∨ p.d≠0
def Copositive (p : RatCubic) := ∀ x y : ℝ, 0≤x → 0≤y → 0≤form p x y

def repeatedSlope (p : RatCubic) : Option ℚ :=
  if p.a≠0 then
    if p.b^2-3*p.a*p.c≠0 then some ((9*p.a*p.d-p.b*p.c)/(2*(p.b^2-3*p.a*p.c)))
    else some (-p.b/(3*p.a))
  else if p.b≠0 then some (-p.c/(2*p.b)) else none

theorem double_root (p : RatCubic) (hn : Nonzero p) (r : ℝ)
    (hv : (p.a:ℝ)*r^3+p.b*r^2+p.c*r+p.d=0)
    (hd : 3*(p.a:ℝ)*r^2+2*p.b*r+p.c=0) :
    ∃ q, repeatedSlope p=some q ∧ (q:ℝ)=r := by
  by_cases ha : p.a≠0
  · have ha' : (p.a:ℝ)≠0 := by exact_mod_cast ha
    by_cases hg : p.b^2-3*p.a*p.c≠0
    · refine ⟨(9*p.a*p.d-p.b*p.c)/(2*(p.b^2-3*p.a*p.c)),by simp [repeatedSlope,ha,hg],?_⟩
      have hg' : (p.b:ℝ)^2-3*p.a*p.c≠0 := by exact_mod_cast hg
      push_cast
      apply (div_eq_iff (mul_ne_zero (by norm_num) hg')).2
      linear_combination 9*(p.a:ℝ)*hv-(3*(p.a:ℝ)*r+p.b)*hd
    · have hg' : (p.b:ℝ)^2-3*p.a*p.c=0 := by exact_mod_cast not_ne_iff.mp hg
      refine ⟨-p.b/(3*p.a),by simp [repeatedSlope,ha,hg],?_⟩
      have he : (3*(p.a:ℝ)*r+p.b)^2=0 := by linear_combination 3*(p.a:ℝ)*hd+hg'
      have he' : 3*(p.a:ℝ)*r+p.b=0 := by exact pow_eq_zero he
      push_cast
      apply (div_eq_iff (mul_ne_zero (by norm_num) ha')).2
      linarith
  · have ha' : p.a=0 := not_ne_iff.mp ha
    by_cases hb : p.b≠0
    · refine ⟨-p.c/(2*p.b),by simp [repeatedSlope,ha',hb],?_⟩
      have hb' : (p.b:ℝ)≠0 := by exact_mod_cast hb
      simp only [ha',Rat.cast_zero,mul_zero,zero_mul,zero_add] at hd
      push_cast
      apply (div_eq_iff (mul_ne_zero (by norm_num) hb')).2
      linarith
    · have hb' : p.b=0 := not_ne_iff.mp hb
      simp [ha',hb'] at hd
      have hc : p.c=0 := by exact_mod_cast hd
      simp [ha',hb',hc] at hv
      exact (by simp [Nonzero,ha',hb',hc,hv] at hn : False).elim

theorem profile_derivative (p : RatCubic) (r : ℝ) :
    HasDerivAt (form p 1) (3*(p.a:ℝ)*r^2+2*p.b*r+p.c) r := by
  have h := (((hasDerivAt_pow 3 r).const_mul (p.a:ℝ)).add
    ((hasDerivAt_pow 2 r).const_mul (p.b:ℝ))).add ((hasDerivAt_id r).const_mul (p.c:ℝ))
  convert h.add_const (p.d:ℝ) using 1
  · funext t; simp [form,cubic]
  · simp; ring

theorem interior_slope (p : RatCubic) (hn : Nonzero p) (hp : Copositive p) {r : ℝ}
    (hr : 0<r) (hv : form p 1 r=0) : ∃ q, repeatedSlope p=some q ∧ (q:ℝ)=r := by
  have hloc : IsLocalMin (form p 1) r := by
    filter_upwards [lt_mem_nhds hr] with y hy
    exact hv.le.trans (hp 1 y (by norm_num) hy.le)
  exact double_root p hn r (by simpa [form,cubic] using hv) (hloc.hasDerivAt_eq_zero (profile_derivative p r))

def candidates (p : RatCubic) : List (ℚ × ℚ) :=
  [(1,0),(0,1)] ++ ((repeatedSlope p).toList.map fun q => (1,q))

def rays (p : RatCubic) : List (ℚ × ℚ) := (candidates p).filter fun (u,v) =>
  0≤u ∧ 0≤v ∧ formQ p u v=0

theorem on_ray (p : RatCubic) {u v : ℚ} (h : (u,v)∈rays p) (t : ℝ) :
    form p (t*u) (t*v)=0 := by
  have hq : 0≤u ∧ 0≤v ∧ formQ p u v=0 := by simpa using (List.mem_filter.mp h).2
  rw [homogeneous,← cast_form,hq.2.2]; simp

theorem zero_iff (p : RatCubic) (hn : Nonzero p) (hp : Copositive p)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    form p x y=0 ↔ (x=0 ∧ y=0) ∨
      ∃ u v : ℚ, (u,v)∈rays p ∧ ∃ t : ℝ, 0≤t ∧ x=t*u ∧ y=t*v := by
  constructor
  · intro h
    have put (u v : ℚ) (hm : (u,v)∈candidates p) (hu : 0≤u) (hv : 0≤v)
        (t : ℝ) (ht : 0<t) (h₁ : x=t*u) (h₂ : y=t*v) :
        (u,v)∈rays p ∧ ∃ s : ℝ, 0≤s ∧ x=s*u ∧ y=s*v := by
      have hz := h
      rw [h₁,h₂,homogeneous,← cast_form] at hz
      have hv0 : ((formQ p u v):ℝ)=0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne')
      have h0 : formQ p u v=0 := by exact_mod_cast hv0
      exact ⟨List.mem_filter.mpr ⟨hm,by simpa using And.intro hu (And.intro hv h0)⟩,
        t,ht.le,h₁,h₂⟩
    by_cases h₁ : x=0
    · by_cases h₂ : y=0
      · exact Or.inl ⟨h₁,h₂⟩
      · exact Or.inr ⟨0,1,put 0 1 (by simp [candidates]) le_rfl (by norm_num) y
          (lt_of_le_of_ne hy (Ne.symm h₂)) (by simp [h₁]) (by simp)⟩
    · have hx' := lt_of_le_of_ne hx (Ne.symm h₁)
      by_cases h₂ : y=0
      · exact Or.inr ⟨1,0,put 1 0 (by simp [candidates]) (by norm_num) le_rfl x hx'
          (by simp) (by simp [h₂])⟩
      · have hy' := lt_of_le_of_ne hy (Ne.symm h₂)
        have hv : form p 1 (y/x)=0 := by
          have ht := homogeneous p x 1 (y/x)
          rw [mul_one,show x*(y/x)=y by field_simp,h] at ht
          exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ h₁)
        obtain ⟨q,hq,hqr⟩ := interior_slope p hn hp (div_pos hy' hx') hv
        have hq0 : (0:ℝ)≤q := hqr ▸ (div_pos hy' hx').le
        exact Or.inr ⟨1,q,put 1 q (by simp [candidates,hq]) (by norm_num)
          (by exact_mod_cast hq0) x hx' (by simp) (by rw [hqr]; field_simp)⟩
  · rintro (⟨rfl,rfl⟩|⟨u,v,hm,t,_,rfl,rfl⟩)
    · simp [form,cubic]
    · exact on_ray p hm t

end BinaryCriticalRays
