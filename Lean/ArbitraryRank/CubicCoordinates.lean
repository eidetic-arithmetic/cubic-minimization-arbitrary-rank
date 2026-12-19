import CubicEntries
import CubicEncoding
import CubicDiagonalTest

/-! Read homogenizing coordinates, integral encodings, matrix columns and the squared length. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {n z : A → ℕ} {hn : Knows A n} {x : (p : A) → Space (Fin (n p))}
  {r : A → ℝ*}

theorem Expr.signed (hz : Knows A z) : Expr D A (fun p => (integer (z p) : ℝ*)) :=
  ((Expr.nat hz.first).sub (Expr.nat hz.second)).congr fun _ => by simp [integer]

theorem Vector.point (hn : Knows A n) (hz : Knows A z) :
    Vector D (Shape.fin hn) (fun p => zvec (Machine.point (n p) (z p))) :=
  fun ⦃_⦄ j _ hi => Expr.signed ((j.known hz).field hi)

theorem Vector.pack (hr : Expr D A r) (hx : Vector D (Shape.fin hn) x) :
    Vector D (Shape.time hn) (fun p => CubicMin.pack (r p) (x p)) := by
  intro B j i hi
  let P (p : B) := i p = none
  have h : Says D B P := hi.same (Shape.zeroSlot (j.known hn))
  let u (p : B) (k : Fin (n (j p))) := bit (i p = some k) * x (j p) k
  have hv : Expr D B (fun p => ∑ k, u p k) := by
    refine Expr.sum (j.known hn) ?_
    intro C l k hk
    have hk' : (Shape.fin (l.known (j.known hn))).Slot k := hk
    have he := Shape.Slot.same (D := D) (hi.pull l) (Shape.spaceSlot hk')
    exact Expr.mul he ((hx.pull j) l k hk')
  refine ((Expr.mul h (hr.pull j)).add hv).congr fun p => ?_
  unfold u P
  cases i p <;> simp [CubicMin.pack,bit]

theorem Vector.aff (h : Vector D (Shape.fin hn) x) :
    Vector D (Shape.time hn) (fun p => CubicMin.aff (x p)) := Vector.pack Expr.one h

theorem Vector.hor (h : Vector D (Shape.fin hn) x) :
    Vector D (Shape.time hn) (fun p => CubicMin.hor (x p)) := Vector.pack Expr.zero h

theorem Vector.spatial {v : (p : A) → Space (Index (n p))}
    (h : Vector D (Shape.time hn) v) :
    Vector D (Shape.fin hn) (fun p => CubicMin.spatial (v p)) :=
  fun ⦃_⦄ j _ hi => h j _ (Shape.spaceSlot (h := j.known hn) hi)

theorem Vector.time {v : (p : A) → Space (Index (n p))}
    (h : Vector D (Shape.time hn) v) :
    Expr D A (fun p => v p none) := h.get (Shape.zeroSlot hn)

variable {ι κ : A → Type} {s : Shape A ι} {t : Shape A κ}
  {v : (p : A) → Space (ι p)} {X : (p : A) → Entries (ι p) (κ p)}

theorem Vector.column {k : ∀ p, ι p} (h : Vector D (t.prod s) X) (hk : s.Slot k) :
    Vector D t (fun p i => X p (i,k p)) :=
  fun ⦃_⦄ j _ hi => h j _ (hi.pair (hk.pull j))

theorem Vector.row {k : ∀ p, κ p} (h : Vector D (t.prod s) X) (hk : t.Slot k) :
    Vector D s (fun p i => X p (k p,i)) :=
  fun ⦃_⦄ j _ hi => h j _ ((hk.pull j).pair hi)

variable [∀ p, Fintype (ι p)]

theorem Vector.length (h : Vector D s v) :
    Expr D A (fun p => measure (v p)) :=
  s.sum (f := fun p i => (v p i)^2) fun j i hi => (h j i hi).pow (Reads.const 2)

theorem Vector.gauge (h : Vector D s v) :
    Expr D A (fun p => CubicMin.gauge (v p)) :=
  Expr.one.add (s.sum (f := fun p i => |v p i|) fun j i hi => (h j i hi).abs)

#print axioms Vector.pack
#print axioms Vector.length
end CubicMin.Machine
