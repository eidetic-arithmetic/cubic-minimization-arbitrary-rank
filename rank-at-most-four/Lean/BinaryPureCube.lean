import BinaryDegenerateMinimum

/-! Exact minimization when the only cubic term is a pure cube. All lower
terms, both signs of the cubic coefficient, and the zero cubic are allowed. -/
namespace BinaryPureCube
open CubicPolyhedra IntegerLineOptimizer BinaryCubicEncoding BinaryDegenerateMinimum BinaryCriticalRays

def fiber (p : Coefficients) : BinaryQuadraticMinimum.Data :=
  ⟨p.xx,p.xy,p.x,⟨p.leading.a,p.yy,p.y,p.c⟩⟩
def onlyY (p : Coefficients) := p.leading.b=0 ∧ p.leading.c=0 ∧ p.leading.d=0
instance (p : Coefficients) : Decidable (onlyY p) := by unfold onlyY; infer_instance

def solveY (p : Coefficients) := transport toPair (BinaryQuadraticMinimum.solve (fiber p))

theorem solveY_correct (p : Coefficients) (hp : onlyY p) :
    Correct (BinaryCoerciveMinimum.eval p) (fun _ => True) (solveY p) := by
  apply transport_correct (D:=fun z => 0≤z 0 ∧ 0≤z 1)
  · apply correct_on (BinaryQuadraticMinimum.solve_correct (fiber p))
    rintro z ⟨hx,hy⟩
    rw [BinaryQuadraticMinimum.poly_eval]
    rcases hp with ⟨hb,hc,hd⟩
    have ex : ((z 0).toNat:ℚ)=(z 0:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have ey : ((z 1).toNat:ℚ)=(z 1:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hy
    simp only [fiber,BinaryQuadraticMinimum.Data.value,RatCubic.eval,BinaryCoerciveMinimum.eval,
      formQ,cubic,toPair,ex,ey,hb,hc,hd]
    ring
  · rintro ⟨u,v⟩
    refine ⟨fun _ => ⟨point (u,v),by simp [point],by simp [point,toPair]⟩,fun _ => trivial⟩

def Pure (p : Coefficients) := p.leading.b=0 ∧ p.leading.c=0 ∧ (p.leading.a=0 ∨ p.leading.d=0)
def solve (f : Objective 2) : Answer (ℕ × ℕ) :=
  let p := collect f
  if onlyY p then solveY p else transport Prod.swap (solveY (exchange p))

theorem solve_correct (f : Objective 2) (hp : Pure (collect f)) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (solve f) := by
  let p := collect f
  have he := funext (collect_eval f)
  rw [← he]
  change Correct (BinaryCoerciveMinimum.eval p) _ _
  by_cases h : onlyY p
  · simpa [solve,p,h] using solveY_correct p h
  · have hy : onlyY (exchange p) := by
      change onlyY p → False at h
      rcases hp with ⟨hb,hc,ha|hd⟩
      · exact ⟨hc,hb,ha⟩
      · exact (h ⟨hb,hc,hd⟩).elim
    have hh : Correct (BinaryCoerciveMinimum.eval p) (fun _ => True)
        (transport Prod.swap (solveY (exchange p))) := by
      apply transport_correct (D:=fun _ => True)
      · apply correct_on (solveY_correct _ hy)
        intro z _
        simp only [BinaryCoerciveMinimum.eval,exchange,Prod.swap,formQ,cubic]
        ring
      · intro z; exact ⟨fun _ => ⟨z.swap,trivial,rfl⟩,fun _ => trivial⟩
    simpa only [solve,show collect f=p from rfl,if_neg h] using hh

end BinaryPureCube
