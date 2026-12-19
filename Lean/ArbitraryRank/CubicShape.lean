import CubicFinite

/-! Uniform indexing of finite types, products and the homogenizing coordinate. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

structure Shape (A : Context) (ι : A → Type) where
  size : A → ℕ
  known : Knows A size
  key : ∀ p, ι p ≃ Fin (size p)

variable {ι κ : A → Type} {n : A → ℕ}
namespace Shape

def atP (s : Shape A ι) (j : Pull D B A) : Shape B (fun p => ι (j p)) :=
  ⟨_,j.known s.known,fun p => s.key (j p)⟩

def fin (h : Knows A n) : Shape A (fun p => Fin (n p)) :=
  ⟨n,h,fun _ => Equiv.refl _⟩

def time (h : Knows A n) : Shape A (fun p => Option (Fin (n p))) :=
  ⟨_,h.succ,fun p => (finSuccEquiv (n p)).symm⟩

def prod (s : Shape A ι) (t : Shape A κ) : Shape A (fun p => ι p × κ p) :=
  ⟨_,s.known.mul t.known,fun p =>
    ((s.key p).prodCongr (t.key p)).trans finProdFinEquiv⟩

def Slot (s : Shape A ι) (i : ∀ p, ι p) := Knows A (fun p => (s.key p (i p)).val)

variable {s : Shape A ι} {t : Shape A κ} {i k : ∀ p, ι p}

theorem Slot.pull (hi : s.Slot i) (j : Pull D B A) :
    (s.atP j).Slot (fun p => i (j p)) := j.known hi

theorem Slot.same (hi : s.Slot i) (hk : s.Slot k) :
    Says D A (fun p => i p = k p) := by
  refine (Says.read (D := D) (A := A) (Reads.testEq hi hk)).congr fun p => ?_
  rw [beq_iff_eq,← Fin.ext_iff,(s.key p).injective.eq_iff]

theorem Slot.pair {l : ∀ p, κ p} (hi : s.Slot i) (hl : t.Slot l) :
    (s.prod t).Slot (fun p => (i p,l p)) := Reads.add hl (t.known.mul hi)

theorem Slot.left {v : ∀ p, ι p × κ p} (h : (s.prod t).Slot v) :
    s.Slot (fun p => (v p).1) := by
  let a p := (s.key p (v p).1, t.key p (v p).2)
  refine (Reads.quot h t.known).congr fun p => ?_
  exact congrArg (fun v => v.1.val) (finProdFinEquiv.symm_apply_apply (a p))

theorem Slot.right {v : ∀ p, ι p × κ p} (h : (s.prod t).Slot v) :
    t.Slot (fun p => (v p).2) := by
  let a p := (s.key p (v p).1, t.key p (v p).2)
  refine (Reads.rem h t.known).congr fun p => ?_
  exact congrArg (fun v => v.2.val) (finProdFinEquiv.symm_apply_apply (a p))

theorem zeroSlot (h : Knows A n) : (time h).Slot (fun _ => none) := Reads.const 0

theorem spaceSlot {u : ∀ p, Fin (n p)} {h : Knows A n} (hi : (fin h).Slot u) :
    (time h).Slot (fun p => some (u p)) := Reads.succ hi

theorem cardinal [∀ p, Fintype (ι p)] (s : Shape A ι) :
    Knows A (fun p => Fintype.card (ι p)) :=
  s.known.congr fun p => (Fintype.card_congr (s.key p)).trans (Fintype.card_fin _) |>.symm

theorem sum [∀ p, Fintype (ι p)] (s : Shape A ι) {f : (p : A) → ι p → ℝ*}
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → ι (j p)),
      (s.atP j).Slot i → Expr D B (fun p => f (j p) (i p))) :
    Expr D A (fun p => ∑ i, f p i) := by
  refine (Expr.sum (v := fun p i => f p ((s.key p).symm i)) s.known ?_).congr
    (fun p => Fintype.sum_equiv (s.key p).symm _ _ (fun _ => rfl))
  intro B j i hi
  exact h j _ (Reads.congr hi fun p => congrArg Fin.val ((s.key (j p)).apply_symm_apply (i p)).symm)

theorem all (s : Shape A ι) {P : (p : A) → ι p → Prop}
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → ι (j p)),
      (s.atP j).Slot i → Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∀ i, P p i) := by
  refine (Says.each (P := fun p i => P p ((s.key p).symm i)) s.known ?_).congr
    (fun p => (s.key p).symm.forall_congr_right)
  intro B j i hi
  exact h j _ (Reads.congr hi fun p => congrArg Fin.val ((s.key (j p)).apply_symm_apply (i p)).symm)

theorem any (s : Shape A ι) {P : (p : A) → ι p → Prop}
    (h : ∀ {B : Context} (j : Pull D B A) (i : (p : B) → ι (j p)),
      (s.atP j).Slot i → Says D B (fun p => P (j p) (i p))) :
    Says D A (fun p => ∃ i, P p i) :=
  (s.all (P := fun p i => ¬P p i) (fun j i hi => (h j i hi).no)).no.congr fun _ => by simp

end Shape

#print axioms Shape.sum
#print axioms Shape.all
end CubicMin.Machine
