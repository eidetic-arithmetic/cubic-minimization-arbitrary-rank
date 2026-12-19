import CubicRealBox
import CubicProbe

/-! The ring-discreteness test is a finite conjunction of tests
on expressions, without additional real quantifiers. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ ι : Type}

/-- A list of terms whose values at any assignment have a prescribed
image. Repetitions and coincidences at special assignments are harmless. -/
structure Family (p : Space Γ → ℝ* → Prop) where
  I : Type
  finite : Fintype I
  get : I → Term Γ
  image : ∀ x y, p x y ↔ ∃ i, (get i).eval x = y

namespace Family
variable {p : Space Γ → ℝ* → Prop}

def start [Fintype ι] {v : Space Γ → Space ι} (a : Tuple v) (b : ℕ) :
    Family fun x => Batch (v x) b 0 where
  I := ι ⊕ Small b
  finite := inferInstance
  get := Sum.elim (fun i => (a.get i).term) (fun d => (Expr.int d.val).term)
  image := by
    intro x y
    rw [Batch]
    constructor
    · rintro (⟨i,rfl⟩|⟨hz,hb⟩)
      · exact ⟨.inl i,(a.get i).spec x⟩
      · obtain ⟨i,hi⟩ := small_of hz hb
        exact ⟨.inr i,hi⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact .inl ⟨i,(a.get i).spec x⟩
      | inr i => exact .inr ⟨⟨_,rfl⟩,small_bound i⟩

def more (p : Space Γ → ℝ* → Prop) (x : Space Γ) (y : ℝ*) : Prop :=
  p x y ∨ ∃ a c, p x a ∧ p x c ∧ (y = a+c ∨ y = a-c ∨ y = a*c)

def extend (a : Family p) : Family (more p) where
  I := a.I ⊕ (a.I × a.I × (Unit ⊕ Bool))
  finite := by let _ := a.finite;infer_instance
  get := Sum.elim a.get (fun ⟨i,j,k⟩ =>
    match k with
    | .inl _ => .add (a.get i) (a.get j)
    | .inr false => .sub (a.get i) (a.get j)
    | .inr true => .mul (a.get i) (a.get j))
  image := by
    intro x y
    have h (i) : p x ((a.get i).eval x) := (a.image _ _).mpr ⟨i,rfl⟩
    constructor
    · rintro (hp|⟨u,v,hu,hv,he⟩)
      · obtain ⟨i,hi⟩ := (a.image _ _).mp hp
        exact ⟨.inl i,hi⟩
      obtain ⟨i,rfl⟩ := (a.image _ _).mp hu
      obtain ⟨j,rfl⟩ := (a.image _ _).mp hv
      rcases he with hh|hh|hh
      · exact ⟨.inr (i,j,.inl ()),hh.symm⟩
      · exact ⟨.inr (i,j,.inr false),hh.symm⟩
      · exact ⟨.inr (i,j,.inr true),hh.symm⟩
    · rintro ⟨i,rfl⟩
      rcases i with i|⟨i,j,k⟩
      · exact .inl (h i)
      refine .inr ⟨_,_,h i,h j,?_⟩
      rcases k with _|(_|_)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

def batches [Fintype ι] {v : Space Γ → Space ι} (a : Tuple v) (b : ℕ) :
    (m : ℕ) → Family (fun x => Batch (v x) b m)
  | 0 => start a b
  | m+1 => (batches a b m).extend

def gap (a : Family p) : Check fun x => ∀ y, p x y → |y| < 1 → y = 0 := by
  let _ := a.finite
  let t (i : a.I) : Expr fun x => (a.get i).eval x := ⟨a.get i,fun _ => rfl⟩
  refine (Check.each fun i => ((t i).abs.lt Expr.one).imp ((t i).eq Expr.zero)).congr
    fun x _ => ⟨?_,fun h i => h _ ((a.image x _).mpr ⟨i,rfl⟩)⟩
  intro h y hy
  obtain ⟨i,rfl⟩ := (a.image x _).mp hy
  exact h i

end Family

def Tuple.discreteAt [Fintype ι] {v : Space Γ → Space ι} (a : Tuple v) (b : ℕ) :
    Check fun x => DiscreteAt b (v x) := (Family.batches a b b).gap

#print axioms Tuple.discreteAt
end CubicMin.RCF
