import CubicQuadraticLift

namespace CubicFreezeCoordinate
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets CubicQuadraticLift
variable {n : ℕ}

abbrev Factor (n : ℕ) := ℤ × Option (Fin n)
def slot (j : Fin (n+1)) (s : ℤ) (i : Fin (n+1)) : Factor n := j.insertNth (α:=fun _ => Factor n) (s,none) (fun k => (1,some k)) i
def one (n : ℕ) : Factor n := (1,none)
def product (a : ℤ) (u v w : Factor n) : ℤ × Monomial n :=
  (a*u.1*v.1*w.1,CubicOrthantReduction.term u.2 v.2 w.2)
def freezeTerm (j : Fin (n+1)) (s a : ℤ) : Monomial (n+1) → ℤ × Monomial n
  | .constant => product a (one n) (one n) (one n)
  | .linear i => product a (slot j s i) (one n) (one n)
  | .quadratic i k => product a (slot j s i) (slot j s k) (one n)
  | .cubic i k l => product a (slot j s i) (slot j s k) (slot j s l)
def freeze (j : Fin (n+1)) (s : ℤ) (f : Input (n+1)) := f.map fun t => freezeTerm j s t.1 t.2

private def val (t : Factor n) (v : V n) : ℝ := (t.1:ℝ)*(t.2.elim 1 v)
private theorem prod (a : ℤ) (u v w : Factor n) (x : V n) :
    ((product a u v w).1:ℝ)*CubicShiftedJets.mon x (product a u v w).2=(a:ℝ)*val u x*val v x*val w x := by
  rcases u with ⟨b,_|i⟩ <;> rcases v with ⟨c,_|k⟩ <;> rcases w with ⟨d,_|l⟩ <;> simp [product,val,CubicOrthantReduction.term,CubicShiftedJets.mon] <;> ring
private theorem vv (j : Fin (n+1)) (s : ℤ) (i : Fin (n+1)) (x : V n) :
    val (slot j s i) x=j.insertNth (α:=fun _ => ℝ) (s:ℝ) x i := by
  refine j.succAboveCases ?_ (fun k => ?_) i <;> simp [val,slot]

theorem correct (j : Fin (n+1)) (s : ℤ) (f : Input (n+1)) (x : V n) :
    value (freeze j s f) x=value f (j.insertNth (α:=fun _ => ℝ) (s:ℝ) x) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    change value (freezeTerm j s t.1 t.2::freeze j s f) x=_
    rw [cons_value,cons_value,ih]
    congr 1
    rcases t with ⟨a,m⟩; cases m <;> simp only [freezeTerm] <;> rw [prod] <;> simp [vv,show val (one n) x=1 by simp [one,val],CubicShiftedJets.mon] <;> ring

theorem degree (j : Fin (n+1)) (s : ℤ) (f : Input (n+1)) (q : IsQuadratic f) : IsQuadratic (freeze j s f) := by
  intro t ht
  obtain ⟨⟨a,m⟩,h,rfl⟩ := List.mem_map.mp ht
  have d := q _ h
  have pr (u v : Factor n) : deg (product a u v (one n)).2≤2 := by
    rcases u with ⟨b,_|i⟩ <;> rcases v with ⟨c,_|k⟩ <;> simp [product,one,CubicOrthantReduction.term,deg]
  cases m <;> simp [deg] at d <;> apply pr

theorem mass (j : Fin (n+1)) (s : ℤ) (f : Input (n+1)) (B : ℕ) (sb : |s|≤(2:ℤ)^B) :
    CubicPolarChart.mass (freeze j s f)≤(2:ℤ)^(3*B)*CubicPolarChart.mass f := by
  let H : ℤ := 2^B
  have h₁ : 1≤H := one_le_pow₀ (by decide)
  have v (i) : |(slot j s i).1|≤H := by
    refine j.succAboveCases ?_ (fun k => ?_) i <;> simp [slot,sb,H,one_le_pow₀ (by decide : (1:ℤ)≤2)]
  have p (a : ℤ) (u v w : Factor n) (hu : |u.1|≤H) (hv : |v.1|≤H) (hw : |w.1|≤H) : |(product a u v w).1|≤(2:ℤ)^(3*B)*|a| := by
    have hh := mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by omega)) hw (abs_nonneg _) (mul_nonneg (by omega) (by omega))
    have eq : (2:ℤ)^(3*B)=H*H*H := by rw [Nat.mul_comm,pow_mul]; ring
    rw [eq,product]; dsimp only; simp only [abs_mul]; nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg a)]
  have oneB : |(one n).1|≤H := by simpa [one] using h₁
  have bound (a : ℤ) (m : Monomial (n+1)) : |(freezeTerm j s a m).1|≤(2:ℤ)^(3*B)*|a| := by
    cases m <;> apply p <;> first | apply v | exact oneB
  induction f with
  | nil => simp [freeze,CubicPolarChart.mass]
  | cons t f ih =>
    change |(freezeTerm j s t.1 t.2).1|+CubicPolarChart.mass (freeze j s f)≤_*(|t.1|+CubicPolarChart.mass f)
    rw [mul_add]; exact add_le_add (bound ..) ih

end CubicFreezeCoordinate
