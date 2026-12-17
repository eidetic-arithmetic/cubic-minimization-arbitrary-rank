import QuadraticOrthantTwo
import BinaryCubicEncoding

/-! The binary cubic optimization problem suffices for every rational
H-polyhedron with recession dimension at most two, in any ambient dimension. -/
namespace RankTwoOrthantTransport
open CubicPolyhedra RationalProjection CubicOrthantReduction IntegerLineOptimizer
open QuadraticOrthantTwo (index pad project project_pad pad_nonnegative)

def binaryMonomial {k : ℕ} : Monomial k → Monomial 2
  | .constant => .constant
  | .linear i => .linear (index i)
  | .quadratic i j => .quadratic (index i) (index j)
  | .cubic i j l => .cubic (index i) (index j) (index l)

def binary {k : ℕ} (f : Objective k) : Objective 2 :=
  f.map (fun t => (t.1,binaryMonomial t.2))

def restrict {k : ℕ} (z : Fin 2 → ℕ) : Fin k → ℕ := fun i => z (index i)

theorem binaryMonomial_eval {k : ℕ} (m : Monomial k) (z : Fin 2 → ℕ) :
    (binaryMonomial m).eval (intPoint z) = m.eval (intPoint (restrict z)) := by
  cases m <;> rfl

theorem binary_eval {k : ℕ} (f : Objective k) (z : Fin 2 → ℕ) :
    evaluate (binary f) (intPoint z) = evaluate f (intPoint (restrict z)) := by
  simp [binary,evaluate,List.map_map,Function.comp_def,binaryMonomial_eval]

theorem restrict_surjective {k : ℕ} (hk : k≤2) :
    Function.Surjective (@restrict k) := by
  intro z
  exact ⟨fun i => (pad z i).toNat,project_pad hk z⟩

abbrev BinarySolver := Objective 2 → Answer (Fin 2 → ℕ)

/-- Interface for the binary minimizer in the two natural-number coordinates
used by BinaryCubicEncoding. -/
abbrev PairSolver := Objective 2 → Answer (ℕ × ℕ)

def coords (p : ℕ × ℕ) : Fin 2 → ℕ := ![p.1,p.2]

def fromPairs (run : PairSolver) : BinarySolver := fun f => transport coords (run f)

theorem fromPairs_correct (run : PairSolver)
    (hr : ∀ f, Correct (fun p => evaluate f (BinaryCubicEncoding.point p)) (fun _ => True) (run f))
    (f : Objective 2) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (fromPairs run f) := by
  have he (p : ℕ × ℕ) : intPoint (coords p) = BinaryCubicEncoding.point p := by
    funext i; fin_cases i <;> rfl
  apply transport_correct (D:=fun _ => True)
  · simpa only [he] using hr f
  · intro z
    exact ⟨fun _ => ⟨(z 0,z 1),trivial,by funext i; fin_cases i <;> rfl⟩,fun _ => trivial⟩

def orthant (run : BinarySolver) : OrthantSolver :=
  fun _ f => transport restrict (run (binary f))

theorem orthant_correct (run : BinarySolver)
    (hr : ∀ g, Correct (fun z => evaluate g (intPoint z)) (fun _ => True) (run g))
    (k : ℕ) (hk : k≤2) (f : Objective k) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (orthant run k f) := by
  apply transport_correct (D:=fun _ => True)
  · simpa only [binary_eval] using hr (binary f)
  · intro z
    obtain ⟨w,hw⟩ := restrict_surjective hk z
    exact ⟨fun _ => ⟨w,trivial,hw⟩,fun _ => trivial⟩

def solve (run : BinarySolver) {n : ℕ} (f : Objective n) (A : List (Inequality n)) :
    Answer (Point n) := CubicOrthantReduction.solve (orthant run) f A

theorem solve_correct (run : BinarySolver)
    (hr : ∀ g, Correct (fun z => evaluate g (intPoint z)) (fun _ => True) (run g))
    {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve run f A) :=
  CubicOrthantReduction.solve_correct _ (orthant_correct run hr) f A hA

theorem solve_pairs_correct (run : PairSolver)
    (hr : ∀ f, Correct (fun p => evaluate f (BinaryCubicEncoding.point p)) (fun _ => True) (run f))
    {n : ℕ} (f : Objective n) (A : List (Inequality n)) (hA : OneRecessionDirection.rank A≤2) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve (fromPairs run) f A) :=
  solve_correct _ (fromPairs_correct run hr) f A hA

/-- Checked execution on raw input: certify the dimension from the cells which
actually occur. An empty output list gives the correct empty-domain answer. -/
def checkedSolve (run : PairSolver) {n : ℕ} (f : Objective n) (A : List (Inequality n)) :
    Option (Answer (Point n)) :=
  let cs := IntegerMonoidCover.cover A
  if cs.all (fun c => decide (c.rays.length≤2)) then some (onCells (orthant (fromPairs run)) f cs)
  else none

theorem checkedSolve_sound (run : PairSolver)
    (hr : ∀ g, Correct (fun p => evaluate g (BinaryCubicEncoding.point p)) (fun _ => True) (run g))
    {n : ℕ} (f : Objective n) (A : List (Inequality n)) {a : Answer (Point n)}
    (ha : checkedSolve run f A=some a) : Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  by_cases h : (IntegerMonoidCover.cover A).all (fun c => decide (c.rays.length≤2))=true
  · simp only [checkedSolve,h,if_true,Option.some.injEq] at ha
    subst a
    have hh := CubicOrthantReduction.onCells_correct _ (orthant_correct _ (fromPairs_correct _ hr)) f
      (IntegerMonoidCover.cover A) (by simpa only [List.all_eq_true,decide_eq_true_eq] using h)
    simpa only [← (IntegerMonoidCover.cover_correct A).2] using hh
  · simp [checkedSolve,h] at ha

theorem checkedSolve_complete (run : PairSolver) {n : ℕ} (f : Objective n) (A : List (Inequality n))
    (hA : OneRecessionDirection.rank A≤2) :
    checkedSolve run f A=some (solve (fromPairs run) f A) := by
  have h : (IntegerMonoidCover.cover A).all (fun c => decide (c.rays.length≤2))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    exact decide_eq_true (((IntegerMonoidCover.cover_correct A).1 c hc).2.2.2.trans hA)
  simp only [checkedSolve,h,if_true]
  rfl

end RankTwoOrthantTransport
