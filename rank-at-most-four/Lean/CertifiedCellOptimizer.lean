import CubicOrthantReduction
import BinaryDegenerateMinimum
import QuadraticOrthantTwo

/-! A partial optimizer can be used on a monoid cover without assuming a
global orthant algorithm. A single certified unbounded cell suffices, even
when another cell has no answer. A minimum requires answers on every cell. -/
namespace CertifiedCellOptimizer
open CubicPolyhedra RationalProjection IntegerLineOptimizer IntegerMonoidCover CubicOrthantReduction

abbrev LocalSolver := (k : ℕ) → Objective k → Option (Answer (Fin k → ℕ))
def Sound (run : LocalSolver) : Prop := ∀ k f a, run k f=some a →
  Correct (fun z => evaluate f (intPoint z)) (fun _ => True) a

def mergePartial {X : Type*} (f : X → ℚ) :
    Option (Answer X) → Option (Answer X) → Option (Answer X)
  | some .unbounded,_ | _,some .unbounded => some .unbounded
  | some a,some b => some (merge f a b)
  | _,_ => none

theorem mergePartial_sound {X : Type*} (f : X → ℚ) (D E : X → Prop)
    (u v : Option (Answer X)) (hu : ∀ a,u=some a → Correct f D a)
    (hv : ∀ a,v=some a → Correct f E a) (w) (hw : mergePartial f u v=some w) :
    Correct f (fun x => D x ∨ E x) w := by
  have left (h : Correct f D .unbounded) : Correct f (fun x => D x ∨ E x) .unbounded := by
    intro B; obtain ⟨x,hx,hb⟩ := h B; exact ⟨x,Or.inl hx,hb⟩
  have right (h : Correct f E .unbounded) : Correct f (fun x => D x ∨ E x) .unbounded := by
    intro B; obtain ⟨x,hx,hb⟩ := h B; exact ⟨x,Or.inr hx,hb⟩
  cases u with
  | none =>
    cases v with
    | none => cases hw
    | some b => cases b <;> cases hw; exact right (hv _ rfl)
  | some a =>
    cases v with
    | none => cases a <;> cases hw; exact left (hu _ rfl)
    | some b =>
      cases a <;> cases b <;> cases hw <;>
        first | exact left (hu _ rfl) | exact right (hv _ rfl) | exact merge_correct (hu _ rfl) (hv _ rfl)

def onList {n : ℕ} (run : LocalSolver) (f : Objective n) : List (Cell n) → Option (Answer (Point n))
  | [] => some .empty
  | c::cs => mergePartial (evaluate f)
      ((run c.rays.length (pullback c f)).map (transport (param c.anchor c.rays))) (onList run f cs)

theorem onList_sound {n : ℕ} {run : LocalSolver} (hr : Sound run) (f : Objective n)
    (cs : List (Cell n)) (a) (ha : onList run f cs=some a) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) a := by
  induction cs generalizing a with
  | nil => cases ha; simp [Correct]
  | cons c cs ih =>
    have hc : ∀ b, ((run c.rays.length (pullback c f)).map (transport (param c.anchor c.rays)))=some b →
        Correct (evaluate f) (fun x => c.contains x) b := by
      intro b h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using hr _ _ _ hv
      · intro x; simp [Cell.contains]
    have h := mergePartial_sound (evaluate f) _ _ _ _ hc (fun a h => ih a h) a ha
    convert h using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (run : LocalSolver) (f : Objective n) (A : List (Inequality n)) :=
  onList run f (cover A)

theorem solve_sound {n : ℕ} {run : LocalSolver} (hr : Sound run) (f : Objective n)
    (A : List (Inequality n)) {a} (ha : solve run f A=some a) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  simpa only [← (cover_correct A).2] using onList_sound hr f (cover A) a ha

def pairVector (z : ℕ × ℕ) : Fin 2 → ℕ := ![z.1,z.2]
def fromPair (alg : Objective 2 → Option (Answer (ℕ × ℕ))) : LocalSolver
  | 2,f => (alg f).map (transport pairVector)
  | _,_ => none

theorem fromPair_sound (alg : Objective 2 → Option (Answer (ℕ × ℕ)))
    (h : ∀ f a, alg f=some a → Correct (fun z => evaluate f (BinaryCubicEncoding.point z)) (fun _ => True) a) :
    Sound (fromPair alg) := by
  intro k f a ha
  match k with
  | 0 | 1 | _+3 => cases ha
  | 2 =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ha
    apply transport_correct (D:=fun _ => True)
    · have he (z) : intPoint (pairVector z)=BinaryCubicEncoding.point z := by
        funext i; fin_cases i <;> rfl
      simpa only [he] using h f v hv
    · intro z; constructor
      · intro _; refine ⟨(z 0,z 1),trivial,?_⟩; funext i; fin_cases i <;> rfl
      · intro _; trivial

/-- Combine both certified binary methods, reusing the coefficient collector. -/
def binary (f : Objective 2) : Option (Answer (ℕ × ℕ)) :=
  match BinaryDegenerateMinimum.checkedSolve f with
  | some a => some a
  | none => BinaryCoerciveMinimum.decideMinimum (BinaryCubicEncoding.collect f)

theorem binary_sound (f : Objective 2) (a) (ha : binary f=some a) :
    Correct (fun z => evaluate f (BinaryCubicEncoding.point z)) (fun _ => True) a := by
  unfold binary at ha
  split at ha
  · cases ha; exact BinaryDegenerateMinimum.checkedSolve_sound f ‹_›
  · have he := funext (BinaryCubicEncoding.collect_eval f)
    rw [← he]
    exact BinaryCoerciveMinimum.decideMinimum_sound _ ha

def checkedSolve {n : ℕ} (f : Objective n) (A : List (Inequality n)) : Option (Answer (Point n)) :=
  (OneRecessionDirection.checkedSolve f A).orElse fun _ =>
    (QuadraticOrthantTwo.checkedSolve f A).orElse fun _ => solve (fromPair binary) f A

theorem checkedSolve_sound {n : ℕ} (f : Objective n) (A : List (Inequality n)) {a}
    (ha : checkedSolve f A=some a) : Correct (evaluate f) (fun x => inPoly A (rational x)) a := by
  cases h₁ : OneRecessionDirection.checkedSolve f A with
  | some b =>
    have h : b=a := Option.some.inj (by simpa [checkedSolve,h₁] using ha)
    exact h ▸ OneRecessionDirection.checkedSolve_sound f A h₁
  | none =>
    cases h₂ : QuadraticOrthantTwo.checkedSolve f A with
    | some b =>
      have h : b=a := Option.some.inj (by simpa [checkedSolve,h₁,h₂] using ha)
      exact h ▸ QuadraticOrthantTwo.checkedSolve_sound f A h₂
    | none =>
      exact solve_sound (fromPair_sound binary binary_sound) f A (by simpa [checkedSolve,h₁,h₂] using ha)

end CertifiedCellOptimizer
