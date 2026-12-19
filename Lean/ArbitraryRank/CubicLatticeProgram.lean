import CubicCoordinates

/-! Compile saturation and bounded universal quantification over integral affine slices. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι κ : Type} [Fintype ι] {T : Entries ι κ}

theorem lattice_lin (h : ZedV T) : ZMap (lin T) := by
  intro x hx i
  rw [lin_apply]
  exact Zed.sum fun j _ => (hx j).mul (h _)

theorem box_lin {b} (h : Box b T) (j) : Box b (lin T (unitV j)) := by
  intro i
  rw [lin_unit]
  exact h _

variable {n k b : A → ℕ} {hn : Knows A n} {hk : Knows A k}
  {X : (p : A) → Entries (Fin (k p)) (Fin (n p))}

theorem Vector.primitive (h : Vector D ((Shape.fin hn).prod (Shape.fin hk)) X)
    (hb : Knows A b) (hz : ∀ p, ZedV (X p)) (hi : ∀ p, Function.Injective (lin (X p)))
    (hc : ∀ p, Box (b p) (X p)) : Says D A (fun p => Primitive (lin (X p))) := by
  refine (Says.allV (Shape.fin hk) (P := fun p v => (∀ i, |v i| < 1) →
    (ZedV (lin (X p) v) ∧ Box (k p * b p) (lin (X p) v)) → v = 0) ?_).congr ?_
  · intro B j v hv _
    have hu : Says D B (fun p => ∀ i, |v p i| < 1) :=
      (Shape.fin (j.known hk)).all fun r i hi => (hv r i hi).abs.lt Expr.one
    have hv' := Vector.apply (s := Shape.fin (j.known hk)) (t := Shape.fin (j.known hn))
      (X := fun p => X (j p)) (h.pull j) hv
    exact hu.imp ((hv'.zbox (j.known (hk.mul hb))).imp (hv.eq Vector.zero))
  intro p
  simpa only [Fintype.card_fin] using
    (RCF.prim_iff (lattice_lin (hz p)) (hi p) (box_lin (hc p))).symm

structure Affine (D : Dialect) (hn : Knows A n) (hk : Knows A k)
    (s : (p : A) → Slice (n p) (k p)) : Prop where
  origin : Vector D (Shape.fin hn) (fun p => (s p).o)
  matrix : Vector D ((Shape.fin hn).prod (Shape.fin hk)) (fun p => mat (s p).M)

namespace Affine
variable {s : (p : A) → Slice (n p) (k p)} {v : (p : A) → Space (Fin (k p))}

theorem pull (h : Affine D hn hk s) (j : Pull D B A) :
    Affine D (j.known hn) (j.known hk) (fun p => s (j p)) :=
  ⟨h.origin.pull j, h.matrix.pull j⟩

theorem linear (h : Affine D hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Vector D (Shape.fin hn) (fun p => (s p).M (v p)) :=
  (h.matrix.apply hv).cong fun _ => by rw [lin_mat]

theorem atPoint (h : Affine D hn hk s) (hv : Vector D (Shape.fin hk) v) :
    Vector D (Shape.fin hn) (fun p => (s p).atPoint (v p)) :=
  h.origin.add (h.linear hv)

end Affine

theorem Says.fixedSlice {o : (p : A) → Space (Fin (n p))}
    {P : (p : A) → Slice (n p) (k p) → Prop}
    (hb : Knows A b) (ho : Vector D (Shape.fin hn) o)
    (h : Vector D ((Shape.fin hn).prod (Shape.fin hk)) X)
    (ho' : ∀ p, ZedV (o p)) (hz : ∀ p, ZedV (X p)) (hc : ∀ p, Box (b p) (X p))
    (body : ∀ {B : Context} (j : Pull D B A) (s : (p : B) → Slice (n (j p)) (k (j p))),
      Affine D (j.known hn) (j.known hk) s → Says D B (fun p => P (j p) (s p))) :
    Says D A (fun p => ∀ s, s.o = o p → s.M = lin (X p) → P p s) := by
  let Q p (hi : Function.Injective (lin (X p))) :=
    ∀ hp : Primitive (lin (X p)), P p ⟨o p,lin (X p),ho' p,lattice_lin (hz p),hi,hp⟩
  refine ((h.inj fun p => (hz p).std).guard (Q := Q) ?_).congr ?_
  · intro B j hi
    have h' : Vector D ((Shape.fin (j.known hn)).prod (Shape.fin (j.known hk)))
        (fun p => X (j p)) := h.pull j
    refine (h'.primitive (j.known hb) (fun p => hz (j p)) hi
      (fun p => hc (j p))).guard (Q := fun p hp =>
        P (j p) ⟨o (j p),lin (X (j p)),ho' _,lattice_lin (hz _),hi p,hp⟩) ?_
    intro C r hp
    refine body (j.thenDo r) _ ⟨(ho.pull j).pull r,?_⟩
    exact (h'.pull r).cong fun _ => (mat_lin _).symm
  intro p
  constructor
  · rintro he ⟨a,M,ha,hM,hi,hp⟩ rfl rfl
    exact he hi hp
  exact fun he hi hp => he _ rfl rfl

theorem Says.slices {P : (p : A) → (k : ℕ) → Slice (n p) k → Prop}
    (hn : Knows A n) (hb : Knows A b)
    (body : ∀ {B : Context} (j : Pull D B A) (k : B → ℕ) (hk : Knows B k)
      (s : (p : B) → Slice (n (j p)) (k p)),
      Affine D (j.known hn) hk s → Says D B (fun p => P (j p) (k p) (s p))) :
    Says D A (fun p => ∀ ⦃k⦄ (s : Slice (n p) k), s.Tested (b p) → P p k s) := by
  let Q (p : A) (k : ℕ) := ∀ o : Space (Fin (n p)), ZedV o → Box (b p) o →
    ∀ X : Entries (Fin k) (Fin (n p)), ZedV X → Box (b p) X →
    ∀ s : Slice (n p) k, s.o = o → s.M = lin X → P p k s
  refine (Says.through hb (P := Q) ?_).congr ?_
  · intro B j k hk
    refine Says.allZ (Shape.fin (j.known hn)) (j.known hb) ?_
    intro C r o ho ho' _
    let l := j.thenDo r
    refine Says.allZ ((Shape.fin (l.known hn)).prod (Shape.fin (r.known hk))) (l.known hb) ?_
    intro E t X h hz hc
    refine Says.fixedSlice (hn := t.known (l.known hn)) (hk := t.known (r.known hk))
      (t.known (l.known hb)) (ho.pull t) h (fun p => ho' (t p)) hz hc ?_
    intro F e s hs
    exact body ((l.thenDo t).thenDo e) _ _ s hs
  intro p
  constructor
  · intro he m s hs
    exact he m hs.1 s.o s.origin hs.2.1 (mat s.M) (fun v => s.int (unitV_zed v.2) v.1)
      (fun v => hs.2.2 v.2 v.1) s rfl (lin_mat _).symm
  intro he m hm _ _ ho _ _ hc s eo eM
  exact he s ⟨hm,eo.symm ▸ ho,by rw [eM];exact box_lin hc⟩

#print axioms Vector.primitive
#print axioms Says.slices
end CubicMin.Machine
