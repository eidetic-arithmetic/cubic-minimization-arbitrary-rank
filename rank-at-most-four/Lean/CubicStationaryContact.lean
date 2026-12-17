import CubicBeyondThree

/-! The stationary contact identities on the original sparse cubic, in every positive chart dimension. -/
namespace CubicStationaryContact
open CubicPolyhedra TernaryLeading CubicSecondOrder CubicCriticalTail
variable {n : ℕ}
abbrev V (n : ℕ) := Fin (n+1) → ℝ
noncomputable section

def mon (x : V n) : Monomial (n+1) → ℝ
  | .constant => 1 | .linear i => x i | .quadratic i j => x i*x j
  | .cubic i j k => x i*x j*x k
def eval (f : Objective (n+1)) (x : V n) := (f.map fun t => (t.1:ℝ)*mon x t.2).sum
def dqMon (x v : V n) : Monomial (n+1) → ℝ
  | .quadratic i j => x i*v j+v i*x j | _ => 0
def firstMon (x v : V n) (m : Monomial (n+1)) :=
  jetTerm x v m+dqMon x v m+(match m with | .linear i => v i | _ => 0)
def first (f : Objective (n+1)) (x v : V n) := (f.map fun t => (t.1:ℝ)*firstMon x v t.2).sum
def dq (f : Objective (n+1)) (x v : V n) := (f.map fun t => (t.1:ℝ)*dqMon x v t.2).sum
def mixMon (d u v : V n) : Monomial (n+1) → ℝ
  | .cubic i j k => d i*(u j*v k+v j*u k)+d j*(u i*v k+v i*u k)+d k*(u i*v j+v i*u j)
  | _ => 0
def hess (f : Objective (n+1)) (d u v : V n) := (f.map fun t => (t.1:ℝ)*mixMon d u v t.2).sum
def path (x : V n) (t : ℝ) (d : V n) : V n := fun i => x i+t*d i

theorem lattice (f : Objective (n+1)) (x : Point (n+1)) : eval f (castPoint x)=(evaluate f x:ℝ) := by
  induction f with
  | nil => simp [eval,evaluate]
  | cons a f ih =>
    obtain ⟨c,m⟩ := a
    change (c:ℝ)*mon (castPoint x) m+eval f (castPoint x)=((c*m.eval x+evaluate f x:ℚ):ℝ)
    rw [ih]; cases m <;> simp [mon,Monomial.eval,castPoint]

private theorem pathD (x d : V n) (i) (t : ℝ) :
    HasDerivAt (fun s => path x s d i) (d i) t := by
  simpa [path] using ((hasDerivAt_id t).mul_const (d i)).const_add (x i)
theorem first_derivative (f : Objective (n+1)) (x d : V n) (t : ℝ) :
    HasDerivAt (fun s => eval f (path x s d)) (first f (path x t d) d) t := by
  induction f with
  | nil => simpa [eval,first] using hasDerivAt_const t (0:ℝ)
  | cons a f ih =>
    obtain ⟨c,m⟩ := a
    change HasDerivAt (fun s => (c:ℝ)*mon (path x s d) m+eval f (path x s d)) ((c:ℝ)*firstMon (path x t d) d m+first f (path x t d) d) t
    apply HasDerivAt.add _ ih
    apply HasDerivAt.const_mul
    cases m with
    | constant => simpa [mon,firstMon,dqMon,jetTerm] using hasDerivAt_const t (1:ℝ)
    | linear i => simpa [mon,firstMon,dqMon,jetTerm] using pathD x d i t
    | quadratic i j => convert (pathD x d i t).mul (pathD x d j t) using 1 <;> simp [mon,firstMon,dqMon,jetTerm] <;> ring
    | cubic i j k => convert ((pathD x d i t).mul (pathD x d j t)).mul (pathD x d k t) using 1 <;> simp [mon,firstMon,dqMon,jetTerm] <;> ring

/- Each coefficient identity is linear in the list of sparse terms. -/
theorem line (f : Objective (n+1)) (x d : V n) (t : ℝ) :
    eval f (path x t d)=eval f x+t*first f x d+t^2*(derivH f d x+quad f d)+t^3*form f d := by
  induction f with
  | nil => simp [eval,first,derivH,quad,form]
  | cons a f ih =>
    obtain ⟨c,m⟩ := a
    change (c:ℝ)*mon (path x t d) m+eval f (path x t d)=
      ((c:ℝ)*mon x m+eval f x)+t*((c:ℝ)*firstMon x d m+first f x d)+
      t^2*((c:ℝ)*jetTerm d x m+derivH f d x+((c:ℝ)*monQ m d+quad f d))+t^3*((c:ℝ)*monH m d+form f d)
    rw [ih]; cases m <;> simp [mon,firstMon,path,monH,monQ,jetTerm,dqMon] <;> ring

theorem first_line (f : Objective (n+1)) (x d v : V n) (t : ℝ) :
    first f (path x t d) v=first f x v+t*(hess f d x v+dq f d v)+t^2*derivH f d v := by
  induction f with
  | nil => simp [first,hess,dq,derivH]
  | cons a f ih =>
    obtain ⟨c,m⟩ := a
    change (c:ℝ)*firstMon (path x t d) v m+first f (path x t d) v=
      (c:ℝ)*firstMon x v m+first f x v+t*((c:ℝ)*mixMon d x v m+hess f d x v+((c:ℝ)*dqMon d v m+dq f d v))+t^2*((c:ℝ)*jetTerm d v m+derivH f d v)
    rw [ih]; cases m <;> simp [firstMon,path,jetTerm,dqMon,mixMon] <;> ring

theorem hessian (f : Objective (n+1)) (d u v : V n) :
    HasDerivAt (fun s => derivH f (path d s u) v) (hess f d u v) 0 := by
  have poly (s : ℝ) : derivH f (path d s u) v=derivH f d v+s*hess f d u v+s^2*derivH f u v := by
    induction f with
    | nil => simp [derivH,hess]
    | cons a f ih =>
      obtain ⟨c,m⟩ := a
      change (c:ℝ)*jetTerm (path d s u) v m+derivH f (path d s u) v=
        (c:ℝ)*jetTerm d v m+derivH f d v+s*((c:ℝ)*mixMon d u v m+hess f d u v)+s^2*((c:ℝ)*jetTerm u v m+derivH f u v)
      rw [ih]; cases m <;> simp [jetTerm,mixMon,path] <;> ring
  simp_rw [poly]
  convert (((hasDerivAt_id (0:ℝ)).mul_const (hess f d u v)).const_add (derivH f d v)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (derivH f u v)) using 1 <;> simp

private theorem polar (f : Objective (n+1)) (d a w v : V n) :
    hess f d (a+w) v=hess f d a v+hess f d w v ∧
    hess f w a d=hess f d a w ∧ dq f w d=dq f d w ∧
    hess f d w w=2*derivH f w d := by
  induction f with
  | nil => simp [hess,dq,derivH]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    rcases ih with ⟨A,B,C,D⟩
    have consH (x y z : V n) : hess ((c,m)::f) x y z=(c:ℝ)*mixMon x y z m+hess f x y z := rfl
    have consQ (x y : V n) : dq ((c,m)::f) x y=(c:ℝ)*dqMon x y m+dq f x y := rfl
    have consJ : derivH ((c,m)::f) w d=(c:ℝ)*jetTerm w d m+derivH f w d := rfl
    simp only [consH,consQ,consJ,A,B,C,mul_add,←D]
    cases m <;> simp [mixMon,dqMon,jetTerm,Pi.add_apply] <;> constructor <;> ring_nf <;> try constructor <;> ring_nf <;> simp

def stationary (f : Objective (n+1)) (d a : V n) :=
  form f d=0 ∧ (∀ u,derivH f d u=0) ∧ quad f d=0 ∧ ∀ u,hess f d a u+dq f d u=0

/-- Includes the nonzero slope term needed on the moving outer slices of the rank-four proof. -/
theorem identities (f : Objective (n+1)) (d a : V n) (h : stationary f d a) (t : ℝ) (w v : V n) :
    eval f (path (a+w) t d)=eval f (a+w)+t*(first f a d+hess f d w w/2) ∧
    first f (path (a+w) t d) v=first f (a+w) v+t*hess f d w v ∧
    first f (path (a+w) t d) d=first f a d+hess f d w w/2 := by
  obtain ⟨hz,hj,hq,hs⟩ := h
  have ae : path a 1 w=a+w := by ext i; simp [path]
  have cent := first_line f a w d 1
  rw [ae,(polar f d a w w).2.1,(polar f d a w w).2.2.1,hs w] at cent
  have ww := (polar f d a w v).2.2.2
  have value (s : ℝ) := line f (a+w) d s
  have eq (s : ℝ) : eval f (path (a+w) s d)=eval f (a+w)+s*(first f a d+hess f d w w/2) := by
    rw [value,hj,hq,hz]; nlinarith only [cent,ww,congrArg (fun z : ℝ => s*z) ww,congrArg (fun z : ℝ => s*z) cent]
  refine ⟨eq t,?_,?_⟩
  · rw [first_line,(polar f d a w v).1,hj]; have := hs v; linear_combination t*this
  · have l := first_derivative f (a+w) d t
    simp_rw [eq] at l
    exact l.unique (by simpa using ((hasDerivAt_id t).mul_const (first f a d+hess f d w w/2)).const_add (eval f (a+w)))
end
end CubicStationaryContact

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicStationaryContact.lattice,
    `CubicStationaryContact.first_derivative,
    `CubicStationaryContact.line,
    `CubicStationaryContact.first_line,
    `CubicStationaryContact.hessian,
    `CubicStationaryContact.identities]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
