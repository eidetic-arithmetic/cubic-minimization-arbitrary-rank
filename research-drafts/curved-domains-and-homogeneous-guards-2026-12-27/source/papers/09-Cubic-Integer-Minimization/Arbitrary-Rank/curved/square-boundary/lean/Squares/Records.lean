import Squares.FreeDegree
import Squares.Pencil
import Squares.Relax

/-!
A second, independent reading of the same terms in rational vector space.
The raw pencil has no vertical shear when it is first read from the cubic.
-/
noncomputable section
namespace Squares.One.Cubic

variable {I : Type}
abbrev Data (I : Type) := Pencil (I → ℚ)

def Records (f : Objective I) :=
  ∃ (P : Data I) (d : Price (I → ℚ)), ∀ (x t : ℤ) (v : I → ℤ),
    P.raw d x t (castGrid v) = 2 * (f x t v : ℚ)

def blank (I : Type) : Data I where
  a := 0
  b₀ := 0
  b₁ := 0
  q := fun _ => 0
  c := fun _ => 0
  q_deg := .const _
  c_deg := .const _
  A := 0
  B := 0
  D := 0
  sa := fun _ _ => rfl
  sb := fun _ _ => rfl
  sd := fun _ _ => rfl
  l₀ := 0
  l₁ := 0
  r₀ := 0
  r₁ := 0
  r₂ := 0

def combine (P Q : Data I) : Data I where
  a := P.a + Q.a
  b₀ := P.b₀ + Q.b₀
  b₁ := P.b₁ + Q.b₁
  q := fun x => P.q x + Q.q x
  c := fun x => P.c x + Q.c x
  q_deg := P.q_deg.add Q.q_deg
  c_deg := P.c_deg.add Q.c_deg
  A := P.A + Q.A
  B := P.B + Q.B
  D := P.D + Q.D
  sa := P.sa.add Q.sa
  sb := P.sb.add Q.sb
  sd := P.sd.add Q.sd
  l₀ := P.l₀ + Q.l₀
  l₁ := P.l₁ + Q.l₁
  r₀ := P.r₀ + Q.r₀
  r₁ := P.r₁ + Q.r₁
  r₂ := P.r₂ + Q.r₂

theorem Records.add {f g : Objective I} (h : Records f) (k : Records g) :
    Records (fun x t v => f x t v + g x t v) := by
  obtain ⟨P,d,he⟩ := h
  obtain ⟨Q,e,hf⟩ := k
  refine ⟨combine P Q,d+e,?_⟩
  intro x t v
  simp only [Int.cast_add,mul_add,← he,← hf,Pencil.raw_eq,combine,Pencil.b,Pencil.l,
    Pencil.r,Pencil.base,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem powers (a : ℚ) (r : ℕ) : PolySeq r (fun x : ℤ => a*(x : ℚ)^r) := by
  induction r with
  | zero => simpa using (PolySeq.const (n := 0) a)
  | succ r ih =>
    convert ih.mulX using 1
    funext x
    rw [smul_eq_mul]
    ring

theorem scalar (a : ℤ) (r s : ℕ) (h : r+s ≤ 3) :
    Records (fun x t (_ : I → ℤ) => a*x^r*t^s) := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  case' inl =>
    refine ⟨{blank I with c := _, c_deg := (powers (2*a) r).mono (by omega)},0,?_⟩
  case' inr.inl =>
    refine ⟨{blank I with q := _, q_deg := (powers (2*a) r).mono (by omega)},0,?_⟩
  case' inr.inr.inl =>
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    case' inl => refine ⟨{blank I with b₀ := 2*a},0,?_⟩
    case' inr => refine ⟨{blank I with b₁ := 2*a},0,?_⟩
  case' inr.inr.inr =>
    have hr : r = 0 := by omega
    subst r
    refine ⟨{blank I with a := 2*a},0,?_⟩
  all_goals
    intro x t v
    simp [Pencil.raw_eq,blank,Pencil.b,Pencil.l,Pencil.r,Pencil.base]
    ring

end Squares.One.Cubic
