import CubicBinaryCriticalHeight
import CubicDegreeDrop

namespace CubicBinaryFace
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicIntegralChart CubicCompactInequality CubicShiftedJets
open CubicQuadraticLift CubicChartWitness
variable {n : ℕ}

def embed {R : Type*} [Zero R] (s : Fin n → Option (Fin 2)) (x : Fin 2 → R) (i : Fin n) : R := (s i).elim 0 x

def term (s : Fin n → Option (Fin 2)) : Monomial n → Option (Monomial 2)
  | .constant => some .constant
  | .linear i => (s i).map .linear
  | .quadratic i j => do return .quadratic (← s i) (← s j)
  | .cubic i j k => do return .cubic (← s i) (← s j) (← s k)

def restrict (s : Fin n → Option (Fin 2)) (f : Input n) : Input 2 :=
  f.filterMap fun t => (term s t.2).map fun m => (t.1,m)

theorem monomial (s : Fin n → Option (Fin 2)) (x : V 2) (m : Monomial n) :
    (term s m).elim 0 (CubicShiftedJets.mon x)=CubicShiftedJets.mon (embed s x) m := by
  cases m with
  | constant => rfl
  | linear i => cases h : s i <;> simp [term,embed,h,CubicShiftedJets.mon]
  | quadratic i j => cases h : s i <;> cases g : s j <;> simp [term,embed,h,g,CubicShiftedJets.mon]
  | cubic i j k => cases h : s i <;> cases g : s j <;> cases l : s k <;> simp [term,embed,h,g,l,CubicShiftedJets.mon]

theorem same_degree (s : Fin n → Option (Fin 2)) {m : Monomial n} {b : Monomial 2} (e : term s m=some b) : deg b=deg m := by
  cases m with
  | constant => simpa [term] using congrArg (Option.map deg) e.symm
  | linear i => cases h : s i <;> simp [term,h] at e <;> subst b <;> rfl
  | quadratic i j => cases h : s i <;> cases g : s j <;> simp [term,h,g] at e <;> subst b <;> rfl
  | cubic i j k => cases h : s i <;> cases g : s j <;> cases l : s k <;> simp [term,h,g,l] at e <;> subst b <;> rfl

theorem value_eq (s : Fin n → Option (Fin 2)) (f : Input n) (x : V 2) :
    value (restrict s f) x=value f (embed s x) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    have m := monomial s x t.2
    cases h : term s t.2 <;> simp [restrict,List.filterMap_cons,h,cons_value] at m ih ⊢ <;> rw [←m] <;> simp [ih]

theorem parts (s : Fin n → Option (Fin 2)) (f : Input n) (k : ℕ) :
    part k (restrict s f)=restrict s (part k f) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    cases h : term s t.2 with
    | none => by_cases a : deg t.2=k <;> simpa [restrict,part,h,a] using ih
    | some b =>
      have e := same_degree s h
      by_cases a : deg t.2=k <;> simpa [restrict,part,h,a,e] using ih

theorem mass (s : Fin n → Option (Fin 2)) (f : Input n) : CubicPolarChart.mass (restrict s f)≤CubicPolarChart.mass f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    cases h : term s t.2 <;> simp [restrict,h,CubicPolarChart.mass] at ih ⊢ <;> linarith only [ih,abs_nonneg t.1]

theorem parts_value (s : Fin n → Option (Fin 2)) (f : Input n) (k : ℕ) (x : V 2) :
    value (part k (restrict s f)) x=value (part k f) (embed s x) := by rw [parts,value_eq]

theorem cube (s : Fin n → Option (Fin 2)) (x : V 2) (h : x∈box 2) : embed s x∈box n := by
  constructor <;> intro i <;> cases e : s i <;> simp [embed,e] <;> first | apply h.1 | apply h.2

theorem scale_cast (s : Fin n → Option (Fin 2)) (v : Point 2) (x : V 2) (t : ℝ)
    (e : ∀ j,(v j:ℝ)=t*x j) : ∀ i,((embed (R:=ℤ) s v i):ℝ)=t*embed s x i := by
  intro i; cases h : s i <;> simp [embed,h,e]

theorem size (s : Fin n → Option (Fin 2)) (v : Point 2) (R : ℕ) (h : ∀ i,|v i|≤(2:ℤ)^R) :
    ∀ i,|embed s v i|≤(2:ℤ)^R := by
  intro i; cases e : s i <;> simp [embed,e] <;> apply h

end CubicBinaryFace
