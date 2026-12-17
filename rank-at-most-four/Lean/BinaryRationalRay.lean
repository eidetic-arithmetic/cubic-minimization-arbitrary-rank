import BinaryDegenerateMinimum

/-! Split integer coordinates into residue classes to reduce any rational
interior double ray to the diagonal. Each sector has an exact optimizer. -/
namespace BinaryDegenerateMinimum
open CubicPolyhedra IntegerLineOptimizer BinaryCriticalRays
open BinaryCubicEncoding

/-- Coefficients of f(Au+r,Bv+s) on one residue class. -/
def rescale (p : Coefficients) (A B r s : ℕ) : Coefficients :=
  ⟨⟨p.leading.a*B^3,p.leading.b*A*B^2,p.leading.c*A^2*B,p.leading.d*A^3⟩,
   (A:ℚ)^2*(3*p.leading.d*r+p.leading.c*s+p.xx),
   (A:ℚ)*B*(2*p.leading.c*r+2*p.leading.b*s+p.xy),
   (B:ℚ)^2*(3*p.leading.a*s+p.leading.b*r+p.yy),
   (A:ℚ)*(3*p.leading.d*r^2+2*p.leading.c*r*s+p.leading.b*s^2+2*p.xx*r+p.xy*s+p.x),
   (B:ℚ)*(3*p.leading.a*s^2+2*p.leading.b*r*s+p.leading.c*r^2+2*p.yy*s+p.xy*r+p.y),
   BinaryCoerciveMinimum.eval p (r,s)⟩

def residuePoint (A B : ℕ) (r z : ℕ × ℕ) := (A*z.1+r.1,B*z.2+r.2)

theorem rescale_eval (p : Coefficients) (A B : ℕ) (r z : ℕ × ℕ) :
    BinaryCoerciveMinimum.eval (rescale p A B r.1 r.2) z =
    BinaryCoerciveMinimum.eval p (residuePoint A B r z) := by
  simp only [BinaryCoerciveMinimum.eval,rescale,residuePoint,Nat.cast_add,Nat.cast_mul,formQ,cubic]; ring

def ScaledSectors (p : Coefficients) (A B : ℕ) : Prop :=
  Admissible (shear (rescale p A B 0 0)) ∧ Admissible (shear (exchange (rescale p A B 0 0)))

instance (p : Coefficients) (A B : ℕ) : Decidable (ScaledSectors p A B) := by
  unfold ScaledSectors; infer_instance

def residueSolve (f : Objective 2) (A B : ℕ) (r : ℕ × ℕ) : Answer (ℕ × ℕ) :=
  transport (residuePoint A B r) (sectorSolve (input (rescale (collect f) A B r.1 r.2)))

theorem residueSolve_correct (f : Objective 2) (A B : ℕ) (h : ScaledSectors (collect f) A B) (r : ℕ × ℕ) :
    Correct (fun z => evaluate f (point z)) (fun z => ∃ u, residuePoint A B r u=z)
      (residueSolve f A B r) := by
  let p := rescale (collect f) A B r.1 r.2
  have hs : Admissible (shear (collect (input p))) ∧ Admissible (shear (exchange (collect (input p)))) := by
    rw [collect_input]; exact h
  apply transport_correct (D:=fun _ => True)
  · apply correct_on (sectorSolve_correct (input p) hs.1 hs.2)
    intro z _
    rw [← collect_eval,collect_input, rescale_eval,collect_eval]
  · intro z; simp

def residueMerge (f : Objective 2) (A B : ℕ) : List (ℕ × ℕ) → Answer (ℕ × ℕ)
  | [] => .empty
  | r::rs => merge (fun z => evaluate f (point z)) (residueSolve f A B r) (residueMerge f A B rs)

theorem residueMerge_correct (f : Objective 2) (A B : ℕ) (h : ScaledSectors (collect f) A B)
    (rs : List (ℕ × ℕ)) :
    Correct (fun z => evaluate f (point z)) (fun z => ∃ r∈rs,∃ u,residuePoint A B r u=z)
      (residueMerge f A B rs) := by
  induction rs with
  | nil => simp [Correct,residueMerge]
  | cons r rs ih =>
    convert merge_correct (residueSolve_correct f A B h r) ih using 2
    simp [List.mem_cons, or_and_right, exists_or]

def slopeSolve (f : Objective 2) (A B : ℕ) : Answer (ℕ × ℕ) :=
  residueMerge f A B ((List.range A).product (List.range B))

theorem slopeSolve_correct (f : Objective 2) (A B : ℕ) (hA : 0<A) (hB : 0<B)
    (h : ScaledSectors (collect f) A B) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (slopeSolve f A B) := by
  apply BinaryQuadraticMinimum.dominated (residueMerge_correct f A B h _) (fun _ _ => trivial)
  intro z _
  refine ⟨z,⟨(z.1%A,z.2%B),List.mem_product.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hA),
    List.mem_range.mpr (Nat.mod_lt _ hB)⟩,(z.1/A,z.2/B),?_⟩,le_rfl⟩
  exact Prod.ext (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)

/-- Rational interior critical ray Bx=Ay. No primitivity hypothesis on A,B
is necessary. The same routine accepts all lower coefficients. -/
theorem rational_double_ray (f : Objective 2) (A B : ℕ) (hA : 0<A) (hB : 0<B)
    (s t : ℚ) (hs : 0≤s) (ht : 0≤t) (hst : 0<s+t)
    (hf : (collect f).leading =
      ⟨t*(A:ℚ)^2,s*(A:ℚ)^2-2*t*A*B,t*(B:ℚ)^2-2*s*A*B,s*(B:ℚ)^2⟩) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (slopeSolve f A B) := by
  apply slopeSolve_correct f A B hA hB
  have ha : (0:ℚ)<A := by exact_mod_cast hA
  have hb : (0:ℚ)<B := by exact_mod_cast hB
  have hp : 0<s*(A:ℚ)+t*(B:ℚ) := by
    rcases lt_or_eq_of_le hs with hh|hh
    · positivity
    · have : 0<t := by linarith
      positivity
  have q : 0<(A:ℚ)^2*B^2*(s*A+t*B) := by positivity
  have qs : 0≤(A:ℚ)^3*B^2*s := by positivity
  have qt : 0≤(A:ℚ)^2*B^3*t := by positivity
  simp only [ScaledSectors,Admissible,middle,shear,exchange,rescale,hf]
  constructor <;> constructor
  all_goals try constructor
  all_goals nlinarith only [q,qs,qt]

end BinaryDegenerateMinimum
