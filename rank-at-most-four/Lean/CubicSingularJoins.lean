import CubicBeyondThree
import Mathlib.Algebra.MvPolynomial.Funext

/-! The joins of singular linear spaces of a sparse cubic over a characteristic-zero field. -/
namespace CubicSingularJoins
open CubicPolyhedra
variable {n : ℕ} {R : Type*} [CommRing R]
abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
def atom (x y z : Vec n R) : Monomial n → R
  | .cubic i j k => x i*y j*z k
  | _ => 0
def tri (f : Objective n) (c : ℚ → R) (x y z : Vec n R) := (f.map fun t => c t.1*atom x y z t.2).sum
def cubic (f : Objective n) (c : ℚ → R) (x : Vec n R) := tri f c x x x
def polar (f : Objective n) (c : ℚ → R) (x v : Vec n R) :=
  tri f c v x x+tri f c x v x+tri f c x x v
theorem expansion (f : Objective n) (c : ℚ → R) (x v : Vec n R) (t : R) :
    cubic f c (fun i => x i+t*v i)=cubic f c x+t*polar f c x v+t^2*polar f c v x+t^3*cubic f c v := by
  unfold cubic polar
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    have cons (u v w : Vec n R) : tri (p::ps) c u v w=c p.1*atom u v w p.2+tri ps c u v w := rfl
    simp only [cons]; rw [ih]
    cases e : p.2 <;> simp [atom] <;> ring

variable {K : Type*} [Field K] [CharZero K]
def castQ (q : ℚ) : K := q
def singular (f : Objective n) (x : Vec n K) := ∀ v,polar f castQ x v=0
theorem value_at_singular (f : Objective n) (x : Vec n K) (hx : singular f x) : cubic f castQ x=0 := by
  have h := hx x; change tri f castQ x x x + tri f castQ x x x + tri f castQ x x x=0 at h
  change tri f castQ x x x=0; linear_combination h/3
theorem join (f : Objective n) (U V : Submodule K (Vec n K))
    (hu : ∀ x∈U,singular f x) (hv : ∀ x∈V,singular f x) :
    ∀ x∈U⊔V,cubic f castQ x=0 := by
  intro x hx
  obtain ⟨u,uh,v,vh,rfl⟩ := Submodule.mem_sup.mp hx
  have h := expansion f castQ u v (1:K)
  simpa [value_at_singular f u (hu u uh),value_at_singular f v (hv v vh),hu u uh v,hv v vh u,Pi.add_def] using h

abbrev Poly (n : ℕ) (K : Type*) [CommSemiring K] := MvPolynomial (Fin n) K
open MvPolynomial
noncomputable def leading (f : Objective n) : Poly n K := cubic f (fun q => C (q:K)) X
noncomputable def linear (a : Vec n K) : Poly n K := ∑ i,C (a i)*X i
def functional (a x : Vec n K) := ∑ i,a i*x i
private theorem eval_tri (f : Objective n) (x : Vec n K) (A B D : Vec n (Poly n K)) :
    eval x (tri f (fun q => C (q:K)) A B D)=
      tri f castQ (fun i => eval x (A i)) (fun i => eval x (B i)) (fun i => eval x (D i)) := by
  induction f with
  | nil => simp [tri]
  | cons p ps ih =>
    change eval x (C (p.1:K)*atom A B D p.2 + tri ps (fun q => C (q:K)) A B D) = (p.1:K)*atom _ _ _ p.2 + tri ps castQ (fun i => eval x (A i)) (fun i => eval x (B i)) (fun i => eval x (D i))
    rw [map_add,map_mul,eval_C,ih]; cases e : p.2 <;> simp [atom]
theorem eval_leading (f : Objective n) (x : Vec n K) : eval x (leading f)=cubic f castQ x := by
  simp [leading,cubic,eval_tri]
noncomputable def quotient (f : Objective n) (a v : Vec n K) : Poly n K :=
  let c : ℚ → Poly n K := fun q => C (q:K)
  let V := fun i => C (v i)
  polar f c X V-linear a*polar f c V X+(linear a)^2*cubic f c V
theorem factor (f : Objective n) (a v : Vec n K) (av : functional a v=1)
    (vanish : ∀ x,functional a x=0 → cubic f castQ x=0) :
    leading f=linear a*quotient f a v := by
  apply MvPolynomial.funext
  intro x
  let t := functional a x
  have ker : functional a (fun i => x i+(-t)*v i)=0 := by
    simp only [functional,mul_add,Finset.sum_add_distrib]
    have he : (∑ i,a i*(-t*v i))=(-t)*functional a v := by simp [functional,Finset.mul_sum,mul_left_comm]
    rw [he,av]; change t + -t*1=0; ring
  have h := expansion f castQ x v (-t)
  rw [vanish _ ker] at h
  have el : eval x (linear a)=t := by simp [linear,t,functional]
  simp only [map_mul,el,quotient,map_add,map_sub,map_pow,polar,eval_tri,eval_C,eval_X,cubic,eval_leading]
  unfold polar cubic at h
  linear_combination -h

theorem factor_of_join (f : Objective n) (U V : Submodule K (Vec n K))
    (hu : ∀ x∈U,singular f x) (hv : ∀ x∈V,singular f x) (a v : Vec n K)
    (av : functional a v=1) (covered : ∀ x,functional a x=0 → x∈U⊔V) :
    leading f=linear a*quotient f a v :=
  factor f a v av (fun x hx => join f U V hu hv x (covered x hx))
theorem reducible_of_hyperplane (f : Objective n) (a v : Vec n K) (av : functional a v=1)
    (vanish : ∀ x, functional a x=0 → cubic f castQ x=0) :
    ¬Irreducible (leading f : Poly n K) := by
  intro hir
  have notUnit (F : Poly n K) (h0 : eval (0 : Vec n K) F=0) : ¬IsUnit F := by
    intro h
    have bad := h.map (eval (0 : Vec n K))
    rw [h0] at bad
    exact not_isUnit_zero bad
  have el : eval (0 : Vec n K) (linear a)=0 := by simp [linear]
  have ez : polar f castQ (0 : Vec n K) v=0 := by
    clear vanish hir
    unfold polar
    induction f with
    | nil => simp [tri]
    | cons p ps ih =>
      have cons (x y z : Vec n K) : tri (p::ps) castQ x y z=(p.1:K)*atom x y z p.2+tri ps castQ x y z := rfl
      simp only [cons]; cases e : p.2 <;> simpa [atom] using ih
  have eq : eval (0 : Vec n K) (quotient f a v)=0 := by
    simp only [quotient,map_add,map_sub,map_mul,map_pow,el,zero_mul,zero_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,sub_zero,add_zero,polar,eval_tri,eval_X,eval_C]
    simpa using ez
  exact (hir.isUnit_or_isUnit (factor f a v av vanish)).elim (notUnit _ el) (notUnit _ eq)
theorem reducible_of_join (f : Objective n) (U V : Submodule K (Vec n K))
    (hu : ∀ x∈U,singular f x) (hv : ∀ x∈V,singular f x) (a v : Vec n K)
    (av : functional a v=1) (covered : ∀ x,functional a x=0 → x∈U⊔V) :
    ¬Irreducible (leading f : Poly n K) :=
  reducible_of_hyperplane f a v av (fun x hx => join f U V hu hv x (covered x hx))

theorem vanishing_codimension (f : Objective n) (S : Submodule K (Vec n K))
    (vanish : ∀ x ∈ S, cubic f castQ x=0) (hir : Irreducible (leading f : Poly n K)) :
    Module.finrank K S+2≤n := by
  classical
  have proper : S≠⊤ := by
    intro he
    have zero : (leading f : Poly n K)=0 := MvPolynomial.funext (fun x => by
      rw [eval_leading,map_zero]; exact vanish x (show x∈S from he ▸ Submodule.mem_top))
    exact hir.ne_zero zero
  have d : Module.finrank K (Vec n K)=n := by simp [Vec]
  have lt : Module.finrank K S<n := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    simpa [d] using h
  change Module.finrank K S+2≤n
  by_contra! hdim
  have qd := S.finrank_quotient_add_finrank
  rw [d] at qd
  obtain ⟨e⟩ : Nonempty ((Vec n K ⧸ S) ≃ₗ[K] K) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [Module.finrank_self]; omega)
  let l := e.toLinearMap.comp S.mkQ
  let a : Vec n K := fun i => l ((Pi.basisFun K (Fin n)) i)
  have eq (x : Vec n K) : functional a x=l x := by
    have h := congrArg l ((Pi.basisFun K (Fin n)).sum_repr x)
    simpa [functional,a,map_sum,Pi.basisFun_repr,smul_eq_mul,mul_comm] using h
  obtain ⟨v,hv1⟩ := (e.surjective.comp S.mkQ_surjective) 1
  apply reducible_of_hyperplane f a v ((eq v).trans hv1) _ hir
  intro x hx
  apply vanish
  rw [eq] at hx
  change e (S.mkQ x)=0 at hx
  have hm : x∈LinearMap.ker S.mkQ := (e.map_eq_zero_iff).mp hx
  rwa [Submodule.ker_mkQ] at hm

theorem codimension (f : Objective n) (U V : Submodule K (Vec n K))
    (hu : ∀ x∈U,singular f x) (hv : ∀ x∈V,singular f x) (hir : Irreducible (leading f : Poly n K)) :
    Module.finrank K (U⊔V : Submodule K (Vec n K))+2≤n :=
  vanishing_codimension f (U⊔V) (join f U V hu hv) hir

theorem rank_four (f : Objective 4) (U V : Submodule K (Vec 4 K)) (hu : ∀ x∈U,singular f x)
    (hv : ∀ x∈V,singular f x) (hir : Irreducible (leading f : Poly 4 K))
    (du : 2≤Module.finrank K U) (dv : 2≤Module.finrank K V) : U=V := by
  have d := codimension f U V hu hv hir
  have left : U=U⊔V := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have right : V=U⊔V := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  exact left.trans right.symm

theorem rank_five (f : Objective 5) (U V : Submodule K (Vec 5 K)) (hu : ∀ x∈U,singular f x)
    (hv : ∀ x∈V,singular f x) (hir : Irreducible (leading f : Poly 5 K))
    (du : 2≤Module.finrank K U) (dv : 2≤Module.finrank K V) :
    1≤Module.finrank K (U⊓V : Submodule K (Vec 5 K)) := by
  have d := codimension f U V hu hv hir
  have s := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega
end CubicSingularJoins

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicSingularJoins.expansion,
    `CubicSingularJoins.value_at_singular,
    `CubicSingularJoins.join,
    `CubicSingularJoins.eval_leading,
    `CubicSingularJoins.factor,
    `CubicSingularJoins.factor_of_join,
    `CubicSingularJoins.reducible_of_hyperplane,
    `CubicSingularJoins.vanishing_codimension,
    `CubicSingularJoins.reducible_of_join,
    `CubicSingularJoins.codimension,
    `CubicSingularJoins.rank_four,
    `CubicSingularJoins.rank_five]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
