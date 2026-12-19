import CubicRealLanguage

/-! Boolean operations, finite conjunctions and real quantification
for the certified real syntax. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
variable {Γ ι : Type} {p q : Space Γ → Prop}

theorem extend_std {x : Space Γ} {y : Space ι} (hx : StdV x) (hy : StdV y) :
    StdV (Sum.elim x y) := by
  rintro (i|i)
  · exact hx i
  · exact hy i

namespace Check

def congr (a : Check p) (h : ∀ x, StdV x → (p x ↔ q x)) : Check q :=
  ⟨a.code,fun x hx => (a.spec x hx).trans (h x hx)⟩
def neg (a : Check p) : Check fun x => ¬p x :=
  ⟨.neg a.code,fun x hx => not_congr (a.spec x hx)⟩
def both (a : Check p) (b : Check q) : Check fun x => p x ∧ q x :=
  ⟨.both a.code b.code,fun x hx => and_congr (a.spec x hx) (b.spec x hx)⟩
def either (a : Check p) (b : Check q) : Check fun x => p x ∨ q x :=
  (a.neg.both b.neg).neg.congr fun _ _ => by tauto
def imp (a : Check p) (b : Check q) : Check fun x => p x → q x :=
  (a.both b.neg).neg.congr fun _ _ => by tauto
def value (v : Bool) : Check fun _ : Space Γ => v = true :=
  if h : v = true then (Expr.zero.eq Expr.zero).congr (fun _ _ => by simp [h])
  else (Expr.zero.lt Expr.zero).congr (fun _ _ => by simp [h])

def each [Fintype ι] {s : ι → Space Γ → Prop} (a : ∀ i, Check (s i)) :
    Check fun x => ∀ i, s i x :=
  ⟨.each fun i => (a i).code,fun x hx => forall_congr' fun i => (a i).spec x hx⟩

def any [Fintype ι] {s : ι → Space Γ → Prop} (a : ∀ i, Check (s i)) :
    Check fun x => ∃ i, s i x :=
  (each fun i => (a i).neg).neg.congr fun _ _ => by simp

def bound (b : ℕ) {s : ℕ → Space Γ → Prop} (a : ∀ i, i ≤ b → Check (s i)) :
    Check fun x => ∀ i ≤ b, s i x :=
  (each (fun i : Fin (b+1) => a i (Nat.le_of_lt_succ i.isLt))).congr fun _ _ =>
    ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h i (Nat.le_of_lt_succ i.isLt)⟩

def allMem (t : Finset ι) {s : ι → Space Γ → Prop} (a : ∀ i ∈ t, Check (s i)) :
    Check fun x => ∀ i ∈ t, s i x :=
  (each (fun i : t => a i i.property)).congr fun _ _ =>
    ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

def someMem (t : Finset ι) {s : ι → Space Γ → Prop} (a : ∀ i ∈ t, Check (s i)) :
    Check fun x => ∃ i ∈ t, s i x :=
  (any (fun i : t => a i i.property)).congr fun _ _ => by
    exact ⟨fun ⟨i,h⟩ => ⟨i,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩

def allV [Fintype ι] (r : Space Γ → Space ι → Prop)
    (a : Check (fun x : Space (Γ ⊕ ι) => r (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Check fun x => ∀ y, StdV y → r x y :=
  ⟨.univ ι a.code,fun x hx => forall_congr' fun y => forall_congr' fun hy =>
    a.spec (Sum.elim x y) (extend_std hx hy)⟩

def exV [Fintype ι] (r : Space Γ → Space ι → Prop)
    (a : Check (fun x : Space (Γ ⊕ ι) => r (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Check fun x => ∃ y, StdV y ∧ r x y :=
  (allV (fun x y => ¬r x y) a.neg).neg.congr fun _ _ => by simp

def allR (r : Space Γ → ℝ* → Prop)
    (a : Check (fun x : Space (Γ ⊕ Unit) => r (x ∘ Sum.inl) (x (.inr ())))) :
    Check fun x => ∀ y, Std y → r x y :=
  (allV (fun x (y : Space Unit) => r x (y ())) a).congr fun _ _ =>
    ⟨fun h y hy => h (fun _ => y) (fun _ => hy),fun h _ hy => h _ (hy ())⟩

def exR (r : Space Γ → ℝ* → Prop)
    (a : Check (fun x : Space (Γ ⊕ Unit) => r (x ∘ Sum.inl) (x (.inr ())))) :
    Check fun x => ∃ y, Std y ∧ r x y :=
  (allR (fun x y => ¬r x y) a.neg).neg.congr fun _ _ => by simp

end Check

theorem Decision.correct (R : Decision) {b : Prop} (a : Check fun _ : Space Empty => b) :
    R.run a.code = true ↔ b := (R.spec a.code).trans (a.spec _ StdV.zero)

#print axioms Decision.correct
end CubicMin.RCF
