import CubicMapProgram
import CubicConeProgram

/-! Uniform access to the marking and its trilinear form. Universal tensor identities need only the coordinate triples. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι : A → Type} {s : Shape A ι}

def Forms (D : Dialect) (s : Shape A ι) (l : (p : A) → Form (ι p)) : Prop :=
  ∀ ⦃B : Context⦄ (j : Pull D B A) (x : (p : B) → Space (ι (j p))),
    Vector D (s.atP j) x → Expr D B (fun p => l (j p) (x p))

def Tris (D : Dialect) (s : Shape A ι) (T : (p : A) → Trilin (ι p)) : Prop :=
  ∀ ⦃B : Context⦄ (j : Pull D B A) (x y z : (p : B) → Space (ι (j p))),
    Vector D (s.atP j) x → Vector D (s.atP j) y → Vector D (s.atP j) z →
    Expr D B (fun p => T (j p) (x p) (y p) (z p))

structure Mark (D : Dialect) (s : Shape A ι) (f : (p : A) → Marked (ι p)) : Prop where
  time : Forms D s (fun p => (f p).time)
  cost : Tris D s (fun p => (f p).B)

variable {l r : (p : A) → Form (ι p)} {T U : (p : A) → Trilin (ι p)}
  {f : (p : A) → Marked (ι p)}
  {x y z : (p : A) → Space (ι p)}

theorem Forms.pull (h : Forms D s l) (j : Pull D B A) :
    Forms D (s.atP j) (fun p => l (j p)) := fun ⦃_⦄ u => h (j.thenDo u)

theorem Forms.eval (h : Forms D s l) (hx : Vector D s x) :
    Expr D A (fun p => l p (x p)) := h (Pull.id D A) _ hx

theorem Tris.pull (h : Tris D s T) (j : Pull D B A) :
    Tris D (s.atP j) (fun p => T (j p)) := fun ⦃_⦄ u => h (j.thenDo u)

theorem Tris.eval (h : Tris D s T) (hx : Vector D s x) (hy : Vector D s y)
    (hz : Vector D s z) : Expr D A (fun p => T p (x p) (y p) (z p)) :=
  h (Pull.id D A) _ _ _ hx hy hz

theorem Mark.pull (h : Mark D s f) (j : Pull D B A) :
    Mark D (s.atP j) (fun p => f (j p)) := ⟨h.time.pull j,h.cost.pull j⟩

variable [∀ p, Fintype (ι p)] {g : (p : A) → Op (ι p)}

theorem Forms.eq (h : Forms D s l) (h' : Forms D s r) :
    Says D A (fun p => ∀ a, l p a = r p a) := by
  refine (s.all (P := fun p i => l p (unitV i) = r p (unitV i)) ?_).congr ?_
  · intro B j _ hi
    exact (h j _ (Vector.unit hi)).eq (h' j _ (Vector.unit hi))
  intro p
  refine ⟨fun he a => ?_,fun he _ => he _⟩
  rw [Form.expand,Form.expand]
  exact Finset.sum_congr rfl fun _ _ => by rw [he]

theorem Tris.eq (h : Tris D s T) (h' : Tris D s U) :
    Says D A (fun p => ∀ a b c, T p a b c = U p a b c) := by
  refine (s.all (P := fun p i => ∀ j k,
    T p (unitV i) (unitV j) (unitV k) = U p (unitV i) (unitV j) (unitV k)) ?_).congr ?_
  · intro B j _ hi
    refine (s.atP j).all ?_
    intro C r _ hl
    refine ((s.atP j).atP r).all ?_
    intro E t _ hk
    have ha := Vector.unit (D := D) ((hi.pull r).pull t)
    have hb := Vector.unit (D := D) (hl.pull t)
    have hc := Vector.unit (D := D) hk
    let e := (j.thenDo r).thenDo t
    exact (h e _ _ _ ha hb hc).eq (h' e _ _ _ ha hb hc)
  intro p
  exact ⟨fun he _ _ _ => by rw [Trilin.ext_units he],fun he _ _ _ => he ..⟩

theorem Mark.symmetry (h : Mark D s f) (hg : Maps D s s g) :
    Says D A (fun p => (f p).Symmetry (g p)) := by
  have ht : Forms D s (fun p => (f p).time.comp (g p)) :=
    fun ⦃_⦄ j _ hx => h.time j _ ((hg.pull j).apply hx)
  have hu : Tris D s (fun p => (f p).jet (g p)) := by
    intro B j x y z hx hy hz
    have a := hg.pull j
    exact (((h.cost j _ y z (a.apply hx) hy hz).add
      (h.cost j x _ z hx (a.apply hy) hz))).add (h.cost j x y _ hx hy (a.apply hz))
  exact (ht.eq (r := fun _ => 0) (fun ⦃_⦄ _ _ _ => Expr.zero)).both
    (hu.eq (U := fun _ => 0) (fun ⦃_⦄ _ _ _ _ _ _ _ => Expr.zero))

theorem Mark.keeps (h : Mark D s f) (hg : Maps D s s g) :
    Says D A (fun p => (∀ x, (f p).time (g p x) = (f p).time x) ∧ ∀ x y z,
      (f p).B (g p x) (g p y) (g p z) = (f p).B x y z) := by
  have ht : Forms D s (fun p => (f p).time.comp (g p)) :=
    fun ⦃_⦄ j _ hx => h.time j _ ((hg.pull j).apply hx)
  have hu : Tris D s (fun p => ((f p).pull (g p)).B) :=
    fun ⦃_⦄ j _ _ _ hx hy hz => h.cost j _ _ _ ((hg.pull j).apply hx)
      ((hg.pull j).apply hy) ((hg.pull j).apply hz)
  exact (ht.eq h.time).both (hu.eq h.cost)

theorem Program.marked (q : Program A) {k : A → ℕ} {hk : Knows A k}
    {a : (p : A) → Slice (q.n p) (k p)} (h : Affine D q.hn hk a) :
    Mark D (Shape.time hk) (fun p => ((a p).model (q.input p)).marked) := by
  refine ⟨?_,?_⟩
  · intro B j _ hx
    exact Vector.time (hn := j.known hk) hx
  intro B j _ _ _ hx hy hz
  have u := Vector.spatial (hn := j.known hk) hx
  have v := Vector.spatial (hn := j.known hk) hy
  have w := Vector.spatial (hn := j.known hk) hz
  have t := Vector.time (hn := j.known hk) hx
  have r := Vector.time (hn := j.known hk) hy
  have l := Vector.time (hn := j.known hk) hz
  let q' := q.pull j
  have e := h.pull j
  have i := Expr.three.mul (q'.cubic e u v w)
  have i' := ((i.add (t.mul (q'.quadratic e v w))).add
    (r.mul (q'.quadratic e u w))).add (l.mul (q'.quadratic e u v))
  have i'' := ((i'.add ((t.mul r).mul (q'.linear e w))).add
    ((t.mul l).mul (q'.linear e v))).add ((r.mul l).mul (q'.linear e u))
  exact i''.add ((((Expr.three.mul t).mul r).mul l).mul (q'.eval e.origin))

#print axioms Mark.symmetry
#print axioms Mark.keeps
#print axioms Program.marked
end CubicMin.Machine
