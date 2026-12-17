import CubicZeroFaceGap
import CubicBeyondThree

namespace CubicShiftedJets
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicCompactInequality CubicChartWitness CubicZeroFaceGap
variable {n : ℕ}

def deg : Monomial n → ℕ
  | .constant => 0 | .linear _ => 1 | .quadratic _ _ => 2 | .cubic _ _ _ => 3
def part (d : ℕ) (f : Input n) := f.filter (fun t => deg t.2=d)
def inwardTerm (a : ℤ) : Monomial n → Input n
  | .cubic i j k => [(a,.quadratic i j),(a,.quadratic i k),(a,.quadratic j k)]
  | _ => []
def inward (f : Input n) := f.flatMap (fun t => inwardTerm t.1 t.2)

def shiftedTerm (b a : ℤ) : Monomial n → Input n
  | .constant => [(a,.constant)]
  | .linear i => [(a,.linear i),(a*b,.constant)]
  | .quadratic i j => [(a,.quadratic i j),(a*b,.linear i),(a*b,.linear j),(a*b^2,.constant)]
  | .cubic i j k => [(a,.cubic i j k),(a*b,.quadratic i j),(a*b,.quadratic i k),(a*b,.quadratic j k),
      (a*b^2,.linear i),(a*b^2,.linear j),(a*b^2,.linear k),(a*b^3,.constant)]
def translate (b : ℤ) (f : Input n) := f.flatMap (fun t => shiftedTerm b t.1 t.2)

def mon (u : V n) : Monomial n → ℝ
  | .constant => 1 | .linear i => u i | .quadratic i j => u i*u j | .cubic i j k => u i*u j*u k
theorem mon_value (u : V n) (m : Monomial n) : power (exponent m) u=mon u m := by
  cases m <;> simp only [mon,exponent,power_add,power_axis,pow_one] <;> simp [power]
theorem cons_value (u : V n) (t : ℤ × Monomial n) (f : Input n) :
    value (t::f) u=(t.1:ℝ)*mon u t.2+value f u := by
  change (t.1:ℝ)*power (exponent t.2) u+_=_
  rw [mon_value]; rfl
theorem app_value (u : V n) (f g : Input n) : value (f++g) u=value f u+value g u := by simp [value,eval,sparse]
private theorem nil_value (u : V n) : value ([] : Input n) u=0 := rfl
private theorem app_mass (f g : Input n) : CubicPolarChart.mass (f++g)=CubicPolarChart.mass f+CubicPolarChart.mass g := by simp [CubicPolarChart.mass]

theorem scale_value (f : Input n) (u : V n) (R : ℝ) :
    value f (fun i => R*u i)=R^3*value (part 3 f) u+R^2*value (part 2 f) u+R*value (part 1 f) u+value (part 0 f) u := by
  induction f with
  | nil => simp [part,nil_value]
  | cons t f ih =>
    rcases t with ⟨a,m⟩; cases m <;>
      simp [part,List.filter_cons,cons_value,mon,deg] at ih ⊢ <;> rw [ih] <;> ring

theorem translate_value (b : ℤ) (f : Input n) (u : V n) :
    value (translate b f) u=value f (fun i => u i+b) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    change value (shiftedTerm b a m++translate b f) u=_
    rw [app_value,ih,cons_value]
    cases m <;> simp [shiftedTerm,cons_value,mon,nil_value] <;> ring

theorem translated_parts (b : ℤ) (f : Input n) (u : V n) :
    value (part 3 (translate b f)) u=value (part 3 f) u ∧
    value (part 2 (translate b f)) u=value (part 2 f) u+(b:ℝ)*value (inward f) u := by
  induction f with
  | nil => simp [inward,translate,part,nil_value]
  | cons t f ih =>
    rcases t with ⟨a,m⟩; cases m <;>
      simp [part,translate,List.filter_cons,shiftedTerm,inward,inwardTerm,deg,cons_value,app_value,mon,nil_value] at * <;>
      constructor <;> linarith only [ih.1,ih.2]

theorem mass_part (k : ℕ) (f : Input n) : CubicPolarChart.mass (part k f)≤CubicPolarChart.mass f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    by_cases z : deg t.2=k <;> simp [part,List.filter_cons,z,CubicPolarChart.mass] at * <;> linarith [abs_nonneg t.1]

theorem mass_inward (f : Input n) : CubicPolarChart.mass (inward f)≤3*CubicPolarChart.mass f := by
  induction f with
  | nil => simp [inward,CubicPolarChart.mass]
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    change CubicPolarChart.mass (inwardTerm a m++inward f)≤3*(|a|+CubicPolarChart.mass f)
    rw [app_mass]; simp only [CubicPolarChart.mass] at ih; cases m <;> simp [inwardTerm,CubicPolarChart.mass] <;> linarith only [ih,abs_nonneg a]

theorem mass_translate (b : ℤ) (nn : 0≤b) (f : Input n) :
    CubicPolarChart.mass (translate b f)≤(b+1)^3*CubicPolarChart.mass f := by
  have term (a : ℤ) (m : Monomial n) :
      CubicPolarChart.mass (shiftedTerm b a m)≤(b+1)^3*|a| := by
    have grow (s : ℕ) (h : s≤3) : (b+1)^s*|a|≤(b+1)^3*|a| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega) h) (abs_nonneg _)
    apply (le_trans _ (grow (deg m) (by cases m <;> simp [deg])))
    cases m <;> simp [deg,shiftedTerm,CubicPolarChart.mass,abs_mul,abs_pow,abs_of_nonneg nn] <;> apply le_of_eq <;> ring
  induction f with
  | nil => simp [translate,CubicPolarChart.mass]
  | cons t f ih =>
    change CubicPolarChart.mass (shiftedTerm b t.1 t.2++translate b f)≤(b+1)^3*(|t.1|+CubicPolarChart.mass f)
    rw [app_mass,mul_add]; exact add_le_add (term ..) ih

theorem coordinate_derivative (f : Input n) (v : V n) : HasDerivAt
    (fun t : ℝ => value (part 3 f) (fun i => v i+t)) (value (inward f) v) 0 := by
  induction f with
  | nil => simpa [part,inward,nil_value] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    cases m with
    | cubic i j k =>
      have d (h : Fin n) : HasDerivAt (fun t : ℝ => v h+t) 1 0 := by simpa using (hasDerivAt_const (0:ℝ) (v h)).add (hasDerivAt_id 0)
      have der := (((d i).mul (d j)).mul (d k)).const_mul (a:ℝ)
      simp only [Function.comp_def,add_zero] at der
      change HasDerivAt _ (value (inwardTerm a (.cubic i j k)++inward f) v) 0
      rw [app_value]
      simp only [part,List.filter_cons,deg,decide_true,if_true,cons_value,mon,inwardTerm,nil_value,add_zero]
      convert der.add ih using 1 <;> first | rfl | ring
    | _ => simpa [part,deg,inward,inwardTerm] using ih

theorem inward_nonneg (f : Input n) (v : V n) (nn : ∀ i,0≤v i) (zero : value (part 3 f) v=0)
    (cop : ∀ u : V n,(∀ i,0≤u i) → 0≤value (part 3 f) u) : 0≤value (inward f) v := by
  apply ge_of_tendsto (coordinate_derivative f v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0<t := ht
  simpa [zero,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr pos.le) (cop _ (fun i => add_nonneg (nn i) pos.le))

end CubicShiftedJets
