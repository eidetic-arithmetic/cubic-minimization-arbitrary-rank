import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardGateCode

/-! Compilation of bounded integer arithmetic into one cubic integer optimization instance. -/

set_option autoImplicit false
namespace CubicMin.Hard



structure Program (A G : Type) where
  depth : ℕ
  rows : Rows A
  gate : G → Args A

namespace Program

variable {A G : Type} (P : Program A G)

def bounded (x : A → ℤ) := ∀ a, |x a| ≤ big P.depth
def solves (x : A → ℤ) :=
  P.bounded x ∧ holds x P.rows ∧ ∀ i, ((P.gate i).map x).test

def accepts := ∃ x, P.solves x

abbrev Name (A G : Type) := A ⊕ Bool ⊕ (G × Gate.Site)
abbrev Address (G : Type) := Option (G × Gate.Order)

def sw : Name A G := .inr (.inl true)
def rad : Name A G := .inr (.inl false)
def loc (g : G) (i : Gate.Site) : Name A G := .inr (.inr (g,i))

def join (x : A → ℤ) (s R : ℤ) (y : G → Gate.Site → ℤ) : Name A G → ℤ
  | .inl a => x a
  | .inr (.inl true) => s
  | .inr (.inl false) => R
  | .inr (.inr (g,i)) => y g i

def suspend (u : Linear A) : Linear (Name A G) :=
  u.rename (fun i => some (Option.elim i sw Sum.inl))

def firstRows : Rows (Name A G) := ge (lin sw) ++ ge (lit 1 - lin sw)
def boxRows (a : A) : Rows (Name A G) :=
  ge (lin rad + lin (.inl a)) ++ ge (lin rad - lin (.inl a))

def req : Address G → Request (Name A G)
  | none => ⟨P.depth, lin sw, lin rad⟩
  | some (g,o) => Gate.orders (loc g) ((P.gate g).map Sum.inl) sw P.depth o

variable [Fintype A] [Fintype G]

noncomputable def outer : Panel (Name A G) where
  walls := firstRows ++ every boxRows ++ P.rows.map suspend ++ every (fun i => Gate.rows (loc i))
  cost := num 1 - flat sw + Text.total fun i => Gate.fee (loc i)

noncomputable def network : Bundle (Name A G) (Address G) := ⟨P.outer, P.req⟩

noncomputable def panel := P.network.panel

abbrev Vars := P.network.Names

noncomputable def output {n : ℕ} (e : P.Vars ≃ Fin n) := P.panel.emit e

variable (z : Name A G → ℤ)

theorem feasible_outer :
    P.outer.feasible z ↔
      (0 ≤ z sw ∧ z sw ≤ 1) ∧
      (∀ a, |z (.inl a)| ≤ z rad) ∧
      holds z (P.rows.map suspend) ∧ ∀ i, Gate.good (fun k => z (loc i k)) := by
  simp only [Panel.feasible, outer, holds_append, holds_every, Gate.holds_rows,
    firstRows, boxRows, holds_ge, Text.read_add, Text.read_sub, read_lin,
    read_lit, and_assoc]
  have he (a : A) : 0 ≤ z rad + z (.inl a) ∧ 0 ≤ z rad - z (.inl a) ↔
      |z (.inl a)| ≤ z rad := by rw [abs_le]; omega
  simp only [he]
  rw [sub_nonneg]

theorem val_outer :
    P.outer.val z = 1 - z sw + ∑ i, Gate.value (fun k => z (loc i k)) := by
  simp only [Panel.val, outer, Text.read_add, Text.read_sub, Text.read_total,
    read_num, read_flat, Gate.read_fee]

omit [Fintype A] [Fintype G] in
theorem exact_req :
    (∀ l, (P.req l).exactAt z) ↔ z rad = big P.depth * z sw ∧
      ∀ g, Gate.linked P.depth ((P.gate g).map (fun a => z (.inl a)))
        (z sw) (fun k => z (loc g k)) := by
  have he (g : G) := Gate.exact_orders (loc g) ((P.gate g).map Sum.inl) sw P.depth z
  constructor
  · intro h
    exact ⟨h none,fun g => (he g).mp fun o => h (some (g,o))⟩
  · rintro ⟨hs,hg⟩ (_|⟨g,o⟩)
    · exact hs
    · exact (he g).mpr (hg g) o

omit [Fintype A] [Fintype G] in
theorem enabled (h : z sw = 1) :
    holds z (P.rows.map suspend) ↔ holds (fun a => z (.inl a)) P.rows := by
  have he : (fun i : Option A => atOne z (some (Option.elim i sw Sum.inl))) =
      atOne (fun a => z (.inl a)) := by
    funext i
    cases i with
    | none => exact h
    | some _ => rfl
  simp only [holds, List.forall_mem_map, suspend, Text.read_rename, he]

omit [Fintype A] [Fintype G] in
theorem disabled (h : z sw = 0) (ha : ∀ a, z (.inl a) = 0) :
    holds z (P.rows.map suspend) := by
  have he : (fun i : Option A => atOne z (some (Option.elim i sw Sum.inl))) = fun _ => 0 := by
    funext i
    cases i with
    | none => exact h
    | some a => exact ha a
  have hr (a : Linear A) : a.read (fun _ => 0) = 0 := by
    induction a <;> simp_all only [Text.read, zero_add, mul_zero]
  simp only [holds, List.forall_mem_map, suspend, Text.read_rename, he, hr,
    le_refl, implies_true]

end Program

end CubicMin.Hard
