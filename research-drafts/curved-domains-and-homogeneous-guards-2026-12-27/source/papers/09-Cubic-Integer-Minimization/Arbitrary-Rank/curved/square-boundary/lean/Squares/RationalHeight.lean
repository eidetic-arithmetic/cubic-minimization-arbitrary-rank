import Squares.Affine
import Squares.Rounded

/-!
Rational univariate heights without an integrality promise. Both the equality
and inequality are on the original lattice. The graph may be empty.
-/
noncomputable section
namespace Squares.One.Cubic
open Set Polynomial Squares.One.Lattice
variable {I : Type}

def stride (a D : ℤ) : Var I → MvPolynomial (Var I) ℤ
  | .x => MvPolynomial.C a + MvPolynomial.C D * MvPolynomial.X .x
  | i => MvPolynomial.X i

theorem stride_degree (a D : ℤ) (i : Var I) : (stride a D i).totalDegree ≤ 1 := by
  cases i with
  | x =>
    apply (MvPolynomial.totalDegree_add _ _).trans
    refine max_le (by rw [MvPolynomial.totalDegree_C]; decide) ?_
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
  | t => simp [stride]
  | free => simp [stride]

theorem stride_eval (a D : ℤ) (z : Var I → ℤ) :
    point (stride a D) z = join (a+D*z .x) (z .t) (fun i => z (.free i)) := by
  funext i
  cases i <;> simp [point,stride,join]

theorem stride_injective (a D : ℤ) (h : 0 < D) :
    Function.Injective (point (stride (I := I) a D)) := by
  intro u v e
  rw [stride_eval,stride_eval] at e
  funext i
  cases i with
  | x =>
    have k : a+D*u .x = a+D*v .x := congrFun e .x
    exact mul_left_cancel₀ h.ne' (add_left_cancel k)
  | t => exact congrFun e .t
  | free i => exact congrFun e (.free i)

def rational (I : Type) (bd : Bool) (s : ℤ[X]) (D : ℤ) : Set (Var I → ℤ) :=
  {z | if bd then eval (z .x) s = D*z .t else eval (z .x) s ≤ D*z .t}

def piece (I : Type) (bd : Bool) (s : ℤ[X]) (D a : ℤ) :=
  {z ∈ rational I bd s D | z .x % D = a}

variable {s q : ℤ[X]} {D a δ : ℤ} {bd : Bool}

theorem partition (I : Type) (bd : Bool) (s : ℤ[X]) (hD : 0 < D) :
    rational I bd s D = ⋃ a ∈ Ico 0 D, piece I bd s D a := by
  ext z
  simp only [mem_iUnion₂,piece,mem_ofPred_eq]
  exact ⟨fun h => ⟨_,⟨Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD⟩,h,rfl⟩,
    fun ⟨_,_,h,_⟩ => h⟩

theorem on_stride (z : Var I → ℤ) (h : Rounded s q D a δ) :
    point (stride a D) z ∈ rational I bd s D ↔
    (bd = true → δ = 0) ∧ z ∈ region I bd q := by
  rw [stride_eval]
  cases bd
  · simp [rational,region,join,h.inequality]
  simp [rational,region,join,h.equality]

theorem piece_eq (I : Type) (bd : Bool) (ha : a ∈ Ico 0 D) (h : Rounded s q D a δ) :
    piece I bd s D a =
      if bd = true → δ = 0 then point (stride a D) '' region I bd q else ∅ := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    let y := join (I := I) (z .x / D) (z .t) (fun i => z (.free i))
    have e : point (stride a D) y = z := by
      rw [stride_eval]
      funext i
      cases i with
      | x =>
        change a + D*(z .x / D) = z .x
        rw [← he,Int.emod_add_mul_ediv]
      | t | free => rfl
    have good := (on_stride (bd := bd) y h).mp (e.symm ▸ hz)
    rw [ite_eq_left good.1]
    exact ⟨y,good.2,e⟩
  split
  · rename_i hδ
    rintro ⟨y,hy,rfl⟩
    refine ⟨(on_stride y h).mpr ⟨hδ,hy⟩,?_⟩
    rw [stride_eval]
    exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_eq_of_lt ha.1 ha.2)
  exact fun h => False.elim h

variable [Fintype I] {f : MvPolynomial (Var I) ℤ}

theorem denominator (hf : f.totalDegree ≤ 3) (bd : Bool) (hd : 0 < D)
    (hs : bd = false → Tall s) :
    Resolved (rational I bd s D) (value f) := by
  rw [partition I bd s hd]
  apply Resolved.biUnion (finite_Ico _ _)
  intro a ha
  obtain ⟨q,δ,h⟩ := Rounded.exists_on s a hd
  rw [piece_eq I bd ha h]
  split
  · apply affine_image (stride a D) f (stride_injective a D hd)
    have deg := (substitution_degree _ (stride_degree a D) f).trans hf
    cases bd
    · exact epigraph deg (h.tall (hs rfl))
    exact graph deg q
  exact Resolved.empty _

theorem rational_square (f : MvPolynomial (Var I) ℤ) (hf : f.totalDegree ≤ 3)
    (a b c D : ℤ) (ha : 0 < a) (hd : 0 < D) (bd : Bool) :
    Resolved {z | if bd then a*z Var.x^2 + b*z Var.x + c = D*z Var.t
      else a*z Var.x^2 + b*z Var.x + c ≤ D*z Var.t} (value f) := by
  simpa only [rational,eval_add,eval_mul,eval_C,eval_pow,eval_X] using
    denominator hf bd hd (fun _ => Tall.quadratic ha b c)

end Squares.One.Cubic
