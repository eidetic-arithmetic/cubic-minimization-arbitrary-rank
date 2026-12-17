import QuadraticPullback

/-! Symbolic finite differences and exact identity tests for the sparse
rational input. Index permutations and cancellation are allowed. -/
namespace CubicDifferences
open CubicPolyhedra CubicOrthantReduction RationalProjection QuadraticPullback
open MvPolynomial

def coefficient {n : ℕ} (f : Objective n) (l : List (Fin n)) : ℚ :=
  (f.map fun t => if (indices t.2).Perm l then t.1 else 0).sum

theorem coefficient_eq {n : ℕ} (f : Objective n) (l : List (Fin n)) :
    coefficient f l = coeff (powers l) (asPolynomial f) := by
  induction f with
  | nil => simp [coefficient,asPolynomial]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change _ + coefficient ts l=coeff _ (C c*m.asPolynomial+asPolynomial ts)
    rw [coeff_add,coeff_C_mul,mono_eq,coeff_monomial,ih]
    by_cases h : (indices m).Perm l <;> simp [h,powers_eq_iff]

theorem coefficient_absent {n : ℕ} (f : Objective n) (d : Fin n →₀ ℕ)
    (h : ∀ t∈f, powers (indices t.2)≠d) : coeff d (asPolynomial f)=0 := by
  induction f with
  | nil => simp [asPolynomial]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change coeff d (C c*m.asPolynomial+asPolynomial ts)=0
    rw [coeff_add,coeff_C_mul,mono_eq,coeff_monomial,if_neg (h _ List.mem_cons_self),
      ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))]; simp

def zeroTest {n : ℕ} (f : Objective n) := f.all fun t => decide (coefficient f (indices t.2)=0)

theorem zeroTest_iff {n : ℕ} (f : Objective n) : zeroTest f=true ↔ asPolynomial f=0 := by
  simp only [zeroTest,List.all_eq_true,decide_eq_true_eq,coefficient_eq]
  constructor
  · intro h; ext d; rw [coeff_zero]
    by_cases he : ∃ t∈f,powers (indices t.2)=d
    · obtain ⟨t,ht,rfl⟩ := he; exact h t ht
    · exact coefficient_absent _ _ (fun t ht eq => he ⟨t,ht,eq⟩)
  · intro h; simp [h]

theorem zero_eval {n : ℕ} {f : Objective n} (h : zeroTest f=true) (x : Point n) :
    evaluate f x=0 := by rw [← polynomial_semantics, (zeroTest_iff _).1 h,map_zero]

/-- Combine equal monomials before a second substitution or coefficient test.
Zero coefficients, permutations and cancellation are handled at insertion. -/
def insertTerm {n : ℕ} (c : ℚ) (m : Monomial n) : Objective n → Objective n
  | [] => if c=0 then [] else [(c,m)]
  | (b,u)::us =>
    if c=0 then (b,u)::us
    else if (indices m).Perm (indices u) then
      if b+c=0 then us else (b+c,u)::us
    else (b,u)::insertTerm c m us

theorem insert_polynomial {n : ℕ} (c : ℚ) (m : Monomial n) (g : Objective n) :
    asPolynomial (insertTerm c m g)=C c*m.asPolynomial+asPolynomial g := by
  induction g with
  | nil => by_cases h : c=0 <;> simp [h,insertTerm,asPolynomial]
  | cons t ts ih =>
    obtain ⟨b,u⟩ := t
    by_cases h : c=0
    · simp [h,insertTerm]
    rw [insertTerm,if_neg h]
    by_cases he : (indices m).Perm (indices u)
    · rw [if_pos he]
      have hu : m.asPolynomial=u.asPolynomial := by rw [mono_eq,mono_eq,(powers_eq_iff _ _).2 he]
      by_cases hz : b+c=0
      · rw [if_pos hz,hu]
        change _=C c*u.asPolynomial+(C b*u.asPolynomial+asPolynomial ts)
        rw [← add_assoc,← add_mul,← map_add,add_comm c b,hz,map_zero,zero_mul,zero_add]
      · rw [if_neg hz,hu]
        change C (b+c)*u.asPolynomial+asPolynomial ts=C c*u.asPolynomial+(C b*u.asPolynomial+asPolynomial ts)
        rw [map_add,add_mul]; ring
    · rw [if_neg he]
      change C b*u.asPolynomial+asPolynomial (insertTerm c m ts)=C c*m.asPolynomial+(C b*u.asPolynomial+asPolynomial ts)
      rw [ih]; ring

def compact {n : ℕ} (f : Objective n) : Objective n :=
  f.foldr (fun t out => insertTerm t.1 t.2 out) []

theorem compact_polynomial {n : ℕ} (f : Objective n) : asPolynomial (compact f)=asPolynomial f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    change asPolynomial (insertTerm t.1 t.2 (compact ts))=C t.1*t.2.asPolynomial+asPolynomial ts
    rw [insert_polynomial,ih]

theorem compact_eval {n : ℕ} (f : Objective n) (x : Point n) : evaluate (compact f) x=evaluate f x := by
  rw [← polynomial_semantics,compact_polynomial,polynomial_semantics]

def scale {n : ℕ} (c : ℚ) (f : Objective n) : Objective n := f.map fun t => (c*t.1,t.2)

theorem eval_scale {n : ℕ} (c : ℚ) (f : Objective n) (x : Point n) :
    evaluate (scale c f) x = c*evaluate f x := by
  induction f with
  | nil => simp [scale,evaluate]
  | cons t ts ih =>
    change (c*t.1)*t.2.eval x+evaluate (scale c ts) x=c*(t.1*t.2.eval x+evaluate ts x)
    rw [ih]; ring

def deltaTerm {n : ℕ} (v : Point n) : Monomial n → Objective n
  | .constant => []
  | .linear i => [(v i,.constant)]
  | .quadratic i j => [(v i,.linear j),(v j,.linear i),((v i:ℚ)*v j,.constant)]
  | .cubic i j k => [(v i,.quadratic j k),(v j,.quadratic i k),(v k,.quadratic i j),
      ((v i:ℚ)*v j,.linear k),((v i:ℚ)*v k,.linear j),((v j:ℚ)*v k,.linear i),
      ((v i:ℚ)*v j*v k,.constant)]

def delta {n : ℕ} (f : Objective n) (v : Point n) : Objective n :=
  f.flatMap fun t => scale t.1 (deltaTerm v t.2)

theorem delta_eval {n : ℕ} (f : Objective n) (v x : Point n) :
    evaluate (delta f v) x = evaluate f (x+v)-evaluate f x := by
  induction f with
  | nil => simp [delta,evaluate]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change evaluate (scale c (deltaTerm v m) ++ delta ts v) x =
      (c*m.eval (x+v)+evaluate ts (x+v))-(c*m.eval x+evaluate ts x)
    rw [eval_append,eval_scale,ih]
    cases m <;> simp [deltaTerm,Monomial.eval,evaluate,Pi.add_apply] <;> ring

def linearCoeff {n : ℕ} (f : Objective n) : Fin n → ℚ := fun i => coefficient f [i]
def constantCoeff {n : ℕ} (f : Objective n) : ℚ := coefficient f []
def linearPoly {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : Objective n :=
  (b,.constant)::(List.finRange n).map fun i => (a i,.linear i)

theorem linear_eval {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (x : Point n) :
    evaluate (linearPoly a b) x=b+dot a (rational x) := by
  simp [linearPoly,evaluate,Monomial.eval,dot,rational,← List.ofFn_eq_map,List.sum_ofFn,Function.comp_def]

def affineTest {n : ℕ} (f : Objective n) : Bool :=
  zeroTest (f ++ scale (-1) (linearPoly (linearCoeff f) (constantCoeff f)))

theorem affine_spec {n : ℕ} (f : Objective n) (h : affineTest f=true) (x : Point n) :
    evaluate f x=constantCoeff f+dot (linearCoeff f) (rational x) := by
  have hh := zero_eval h x
  rw [eval_append,eval_scale,linear_eval] at hh
  linarith

theorem delta_low {n : ℕ} (f : Objective n) (v : Point n) : IsQuadratic (delta f v) := by
  intro t ht
  obtain ⟨⟨_,m⟩,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  change Low u.2
  cases m with
  | constant => simp [deltaTerm] at hu
  | linear i => obtain rfl := List.mem_singleton.mp hu; trivial
  | quadratic i j =>
    simp only [deltaTerm,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> trivial
  | cubic i j k =>
    simp only [deltaTerm,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

end CubicDifferences
