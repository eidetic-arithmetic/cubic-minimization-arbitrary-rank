import CubicBinder
import CubicRealRank

/-! Evaluate real vectors and linear maps, test integer boxes and quantify their points. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

variable {ι κ : A → Type} {s : Shape A ι} {t : Shape A κ}
  {x y : (p : A) → Space (ι p)} {n : A → ℕ} {f : A → ℝ*}

theorem Expr.zbox (h : Expr D A f) (hn : Knows A n) :
    Says D A (fun p => Zed (f p) ∧ |f p| ≤ (n p : ℝ*)) := by
  let P (p : A) (i : ℕ) := f p = (i:ℝ*) ∨ f p = -(i:ℝ*)
  have he : Says D A (fun p => ∃ i ≤ n p, P p i) :=
    Says.existsThrough hn fun j i hi =>
      ((h.pull j).eq (Expr.nat hi)).either ((h.pull j).eq (Expr.nat hi).neg)
  refine he.congr fun p => ⟨?_,?_⟩
  · rintro ⟨i,hi,h'|h'⟩
    · rw [h']
      exact ⟨⟨(i:ℤ),by simp⟩,by simpa using (Nat.cast_le (α := ℝ*) |>.mpr hi)⟩
    rw [h']
    exact ⟨⟨-(i:ℤ),by simp⟩,by simpa using (Nat.cast_le (α := ℝ*) |>.mpr hi)⟩
  rintro ⟨⟨z,hz⟩,ha⟩
  rw [hz] at ha
  have he : (z.natAbs:ℝ*) = |(z:ℝ*)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have h' : z.natAbs ≤ n p := Nat.cast_le (α := ℝ*) |>.mp (he.trans_le ha)
  refine ⟨_,h',?_⟩
  unfold P
  rw [hz,he]
  rcases le_total 0 (z:ℝ*) with h₁|h₁
  · exact Or.inl (abs_of_nonneg h₁).symm
  exact Or.inr (by rw [abs_of_nonpos h₁,neg_neg])

namespace Vector

theorem cong (h : Vector D s x) (he : ∀ p, x p = y p) : Vector D s y := funext he ▸ h

theorem zero : Vector D s (fun _ => 0) := fun ⦃_⦄ _ _ _ => Expr.zero

theorem unit [∀ p, Fintype (ι p)] {i : ∀ p, ι p} (hi : s.Slot i) :
    Vector D s (fun p => unitV (i p)) := by
  intro B j k hk
  refine ((Shape.Slot.same (D := D) hk (hi.pull j)).ite Expr.one Expr.zero).congr fun p => ?_
  simp [unitV,Pi.single_apply]

theorem add (h : Vector D s x) (g : Vector D s y) :
    Vector D s (fun p => x p + y p) := fun ⦃_⦄ j i hi => (h j i hi).add (g j i hi)

theorem sub (h : Vector D s x) (g : Vector D s y) :
    Vector D s (fun p => x p - y p) := fun ⦃_⦄ j i hi => (h j i hi).sub (g j i hi)

theorem smul (h : Vector D s x) (hf : Expr D A f) :
    Vector D s (fun p => f p • x p) := fun ⦃_⦄ j i hi => (hf.pull j).mul (h j i hi)

theorem eq (h : Vector D s x) (g : Vector D s y) : Says D A (fun p => x p = y p) :=
  (s.all (P := fun p i => x p i = y p i) (fun j i hi => (h j i hi).eq (g j i hi))).congr
    fun _ => funext_iff.symm

theorem box (h : Vector D s x) (hn : Knows A n) :
    Says D A (fun p => Box (n p) (x p)) :=
  s.all (P := fun p i => |x p i| ≤ (n p:ℝ*)) fun j i hi =>
    (h j i hi).abs.le (Expr.nat (j.known hn))

theorem zbox (h : Vector D s x) (hn : Knows A n) :
    Says D A (fun p => ZedV (x p) ∧ Box (n p) (x p)) :=
  (s.all (P := fun p i => Zed (x p i) ∧ |x p i| ≤ (n p:ℝ*))
    fun j i hi => (h j i hi).zbox (j.known hn)).congr fun _ =>
      ⟨fun e => ⟨fun i => (e i).1,fun i => (e i).2⟩,fun e i => ⟨e.1 i,e.2 i⟩⟩

variable [∀ p, Fintype (ι p)] {X : (p : A) → Entries (ι p) (κ p)}

theorem apply (H : Vector D (t.prod s) X) (h : Vector D s x) :
    Vector D t (fun p => lin (X p) (x p)) := by
  intro B j i hi
  simp only [lin_apply]
  refine (s.atP j).sum ?_
  intro C k l hl
  exact ((h.pull j) k l hl).mul ((H.pull j) k _ ((hi.pull k).pair hl))

theorem inj [∀ p, Fintype (κ p)] (h : Vector D (t.prod s) X) (hs : ∀ p, StdV (X p)) :
    Says D A (fun p => Function.Injective (lin (X p))) := by
  refine (Says.allV (P := fun p v => lin (X p) v = 0 → v = 0) s ?_).congr
    (fun p => (RCF.inj_iff (hs p).lin).symm)
  intro B j v hv _
  exact ((Vector.apply (s := s.atP j) (t := t.atP j) (X := fun p => X (j p)) (h.pull j) hv).eq Vector.zero).imp (hv.eq Vector.zero)

end Vector

theorem Says.allZ {P : (p : A) → Space (ι p) → Prop} (s : Shape A ι) (hn : Knows A n)
    (h : ∀ {B : Context} (j : Pull D B A) (y : (p : B) → Space (ι (j p))),
      Vector D (s.atP j) y → (∀ p, ZedV (y p)) → (∀ p, Box (n (j p)) (y p)) →
      Says D B (fun p => P (j p) (y p))) :
    Says D A (fun p => ∀ y, ZedV y → Box (n p) y → P p y) := by
  refine (Says.allV (P := fun p y => ZedV y ∧ Box (n p) y → P p y) s ?_).congr
    (fun _ => ⟨fun he y hz hb => he _ hz.std ⟨hz,hb⟩,fun he y _ hy => he _ hy.1 hy.2⟩)
  intro B j y hy _
  exact (hy.zbox (j.known hn)).guarded fun k hh =>
    h (j.thenDo k) _ (hy.pull k) (fun p => (hh p).1) (fun p => (hh p).2)

#print axioms Vector.inj
#print axioms Says.allZ
end CubicMin.Machine
