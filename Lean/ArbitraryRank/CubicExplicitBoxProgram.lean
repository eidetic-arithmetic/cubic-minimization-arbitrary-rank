import CubicExplicitColumns

/-! Uniformly test the bounded rational hyperplanes and the scalar lattice levels. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Powers
variable {A : Context} {D : Dialect} {n m a b B r k : A → ℕ}
  {ι : A → Type} [∀ p, Fintype (ι p)] {s : Shape A ι} {x y : (p : A) → Space (ι p)}


theorem dot_program (hx : Machine.Vector D s x) (hy : Machine.Vector D s y) :
    Expr D A (fun p => x p ⬝ᵥ y p) :=
  s.sum (f := fun p i => x p i * y p i) fun j i hi => (hx j i hi).mul (hy j i hi)

theorem free_program (hx : Machine.Vector D s x) (hn : Knows A n) :
    Says D A (fun p => FreeOf (n p) (x p)) := by
  unfold FreeOf
  refine Says.allZ s hn ?_
  intro B j a ha _ _
  exact ((dot_program ha (hx.pull j)).eq Expr.zero).imp (ha.eq Machine.Vector.zero)

theorem levels_program (hx : Machine.Vector D s x) (hn : Knows A n) :
    Says D A (fun p => LevelsAt (n p) (x p)) := by
  unfold LevelsAt
  refine Says.allZ s hn ?_
  intro B j a ha _ _
  have hv := dot_program ha (hx.pull j)
  exact ((hv.abs.le (Expr.nat (j.known hn))).imp (hv.zbox (j.known hn))).congr
    fun _ => ⟨fun e q => (e q).1,fun e q => ⟨e q,q⟩⟩

theorem arch_program (hB : Knows A B) (hm : Knows A m) (hn : Knows A n) :
    Knows A (fun p => archLimit (cap (B p)) (m p) (n p)) := by
  have hh := compute_cap hB
  have hc := compute_cut (((hh.add hm).add hn).add (hh.mul hm))
  have hv := (Reads.const 3).pow hc
  exact hh.mul ((hv.pow hm).mul hv)

theorem le_program (hn : Knows A n) (hm : Knows A m) :
    Says D A (fun p => n p ≤ m p) :=
  ((Expr.nat hn).le (Expr.nat hm)).congr fun _ => Nat.cast_le

#print axioms free_program
#print axioms levels_program
#print axioms arch_program
end CubicMin.Explicit
