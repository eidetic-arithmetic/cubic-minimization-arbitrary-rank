import TernaryRationalCones

/-! A rational repeated plane with a nonnegative linear cofactor. The
normal may have both signs and its zero set may meet several orthant faces.
All coefficients of degree at most two are unrestricted. -/
namespace TernarySquaredPlane
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySecondOrder
open TernaryRationalZero TernaryCriticalTail TernaryRationalCones TernarySlices

abbrev Perm := Equiv.Perm (Fin 3)
def normal (σ : Perm) (p a b : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  p*x (σ.symm 0)-a*x (σ.symm 1)-b*x (σ.symm 2)
def linear (c : Fin 3 → ℚ) (x : Fin 3 → ℝ) : ℝ := ∑ i,(c i:ℝ)*x i
def shape (f : Objective 3) (σ : Perm) (p a b : ℕ) (c : Fin 3 → ℚ) :=
  ∀ x,form f x=normal σ p a b x^2*linear c x

theorem copos (f : Objective 3) (σ : Perm) (p a b : ℕ) (c : Fin 3 → ℚ) (hc : ∀ i,0≤c i)
    (h : shape f σ p a b c) : copositive f := by
  intro x hx; rw [h]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (by exact_mod_cast hc i) (hx i)))

theorem derivative_value (f : Objective 3) (σ : Perm) (p a b : ℕ) (c : Fin 3 → ℚ)
    (h : shape f σ p a b c) (x y : Fin 3 → ℝ) :
    derivH f x y=2*normal σ p a b x*normal σ p a b y*linear c x+normal σ p a b x^2*linear c y := by
  let n := normal σ p a b
  have he (t : ℝ) : form f (fun i => x i+t*y i)=(n x+t*n y)^2*(linear c x+t*linear c y) := by
    rw [h]
    have hn : normal σ p a b (fun i => x i+t*y i)=n x+t*n y := by dsimp [n,normal]; ring
    have hl : linear c (fun i => x i+t*y i)=linear c x+t*linear c y := by
      dsimp [linear]; simp only [Fin.sum_univ_three]; ring
    rw [hn,hl]
  have hd := derivative f x y
  rw [funext he] at hd
  have h₁ := ((hasDerivAt_id (0:ℝ)).mul_const (n y)).const_add (n x)
  have h₂ := ((hasDerivAt_id (0:ℝ)).mul_const (linear c y)).const_add (linear c x)
  have h₃ := hd.unique ((h₁.pow 2).mul h₂)
  dsimp only [id_eq] at h₃
  unfold n at h₃; simp at h₃; linarith only [h₃]

def first (σ : Perm) (p a : ℕ) : Point 3 := fun i => ![(a:ℤ),(p:ℤ),0] (σ i)
def second (σ : Perm) (p b : ℕ) : Point 3 := fun i => ![(b:ℤ),0,(p:ℤ)] (σ i)

theorem plane_cone (f : Objective 3) (σ : Perm) (p a b : ℕ) (hp : 0<p)
    (c : Fin 3 → ℚ) (h : shape f σ p a b c) : zeroCone f (first σ p a) (second σ p b) := by
  have h₁ (i : Fin 3) : 0≤first σ p a i := by
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    fin_cases j <;> simp [first]
  have h₂ (i : Fin 3) : 0≤second σ p b i := by
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    fin_cases j <;> simp [second]
  refine ⟨h₁,?_,h₂,?_,?_⟩
  · intro hz; have he := congrFun hz (σ.symm 1); simp [first] at he; omega
  · intro hz; have he := congrFun hz (σ.symm 2); simp [second] at he; omega
  · intro s t _ _
    let z := fun i => s*castPoint (first σ p a) i+t*castPoint (second σ p b) i
    have hz : normal σ p a b z=0 := by simp [normal,z,castPoint,first,second]; ring
    change form f z=0 ∧ _
    constructor
    · rw [h,hz]; ring
    · intro y
      rw [derivative_value f σ p a b c h z y,hz]; ring

theorem plane_span (σ : Perm) (p a b : ℕ) (hp : 0<p) (x : Fin 3 → ℝ)
    (hx : ∀ i,0≤x i) (hn : normal σ p a b x=0) : inCone (first σ p a) (second σ p b) x := by
  have pos : (0:ℝ)<p := by exact_mod_cast hp
  refine ⟨x (σ.symm 1)/p,x (σ.symm 2)/p,div_nonneg (hx _) pos.le,div_nonneg (hx _) pos.le,?_⟩
  funext i; obtain ⟨j,rfl⟩ := σ.symm.surjective i
  dsimp [normal] at hn
  fin_cases j <;> simp [castPoint,first,second] <;> field_simp <;> linarith only [hn]

theorem witness (f : Objective 3) (σ : Perm) (p a b : ℕ) (hp : 0<p) (c : Fin 3 → ℚ)
    (hnc : c≠0) (h : shape f σ p a b c) : rationalWitness f := by
  apply rational_witness_of_cones
  intro x hx
  have hn : normal σ p a b x=0 := by
    by_contra nz
    have hz := hx.2.1
    rw [h] at hz
    have hl := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ nz)
    apply hnc; funext i
    let e : Fin 3 → ℝ := fun j => if j=i then 1 else 0
    have he : linear c e=(c i:ℝ) := by simp [e,linear,mul_ite]
    have hd := hx.2.2.1 e
    rw [derivative_value f σ p a b c h,hl,he,mul_zero,zero_add] at hd
    have z := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ nz)
    exact_mod_cast z
  exact ⟨_,_,plane_cone f σ p a b hp c h,plane_span σ p a b hp x (fun i => (hx.1.1 i).1) hn⟩

def solve (f : Objective 3) (σ : Perm) (p a b : ℕ) (hp : 0<p) (c : Fin 3 → ℚ)
    (hc : ∀ i,0≤c i) (hnc : c≠0) (h : shape f σ p a b c) : Answer (Point 3) :=
  TernaryCriticalTail.solve f (copos f σ p a b c hc h) (witness f σ p a b hp c hnc h)

theorem solve_correct (f : Objective 3) (σ : Perm) (p a b : ℕ) (hp : 0<p) (c : Fin 3 → ℚ)
    (hc : ∀ i,0≤c i) (hnc : c≠0) (h : shape f σ p a b c) :
    Correct (evaluate f) nonneg (solve f σ p a b hp c hc hnc h) := TernaryCriticalTail.solve_correct .. 

end TernarySquaredPlane
