import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardText

/-! A notation for finite systems of affine rows and integral cubic costs. -/

set_option autoImplicit false
namespace CubicMin.Hard


abbrev Linear (ι : Type) := Text (Option ι)
abbrev Mon (ι : Type) := Option ι × Option ι × Option ι
abbrev Cube (ι : Type) := Text (Mon ι)
abbrev Rows (ι : Type) := List (Linear ι)

variable {ι κ : Type}

def atOne (x : ι → ℤ) : Option ι → ℤ
  | none => 1
  | some i => x i

def atCube (x : ι → ℤ) (m : Mon ι) :=
  atOne x m.1 * atOne x m.2.1 * atOne x m.2.2

def lin (i : ι) : Linear ι := .var (some i)
def lit (c : ℤ) : Linear ι := .times c (.var none)
def mon (i j k : ι) : Cube ι := .var (some i, some j, some k)
def flat (i : ι) : Cube ι := .var (some i, none, none)
def num (c : ℤ) : Cube ι := .times c (.var (none, none, none))

def holds (x : ι → ℤ) (L : Rows ι) : Prop :=
  ∀ a ∈ L, 0 ≤ a.read (atOne x)

def ge (u : Linear ι) : Rows ι := [u]
def eqn (u v : Linear ι) : Rows ι := [u-v, v-u]
noncomputable def every [Fintype κ] (f : κ → Rows ι) : Rows ι :=
  Finset.univ.toList.flatMap f

@[simp] theorem read_lin (x : ι → ℤ) (i : ι) :
    (lin i).read (atOne x) = x i := rfl
@[simp] theorem read_lit (x : ι → ℤ) (c : ℤ) :
    (lit c).read (atOne x) = c := by simp [lit, atOne]
@[simp] theorem read_mon (x : ι → ℤ) (i j k : ι) :
    (mon i j k).read (atCube x) = x i * x j * x k := rfl
@[simp] theorem read_flat (x : ι → ℤ) (i : ι) :
    (flat i).read (atCube x) = x i := by simp [flat, atCube, atOne]
@[simp] theorem read_num (x : ι → ℤ) (c : ℤ) :
    (num c).read (atCube x) = c := by simp [num, atCube, atOne]

@[simp] theorem holds_ge (x : ι → ℤ) (u : Linear ι) :
    holds x (ge u) ↔ 0 ≤ u.read (atOne x) := by simp [holds, ge]

@[simp] theorem holds_eqn (x : ι → ℤ) (u v : Linear ι) :
    holds x (eqn u v) ↔ u.read (atOne x) = v.read (atOne x) := by
  simp [holds, eqn]
  omega

@[simp] theorem holds_append (x : ι → ℤ) (a b : Rows ι) :
    holds x (a++b) ↔ holds x a ∧ holds x b := by
  simp [holds, or_imp, forall_and]

@[simp] theorem holds_every [Fintype κ] (x : ι → ℤ) (f : κ → Rows ι) :
    holds x (every f) ↔ ∀ j, holds x (f j) := by
  simp [holds, every]
  exact ⟨fun h i a ha => h a i ha, fun h a i => h i a⟩

def widen (e : ι → κ) (L : Rows ι) : Rows κ :=
  L.map (Text.rename (Option.map e))

def reindex (e : ι → κ) (c : Cube ι) : Cube κ :=
  c.rename fun m => ((m.1.map e), m.2.1.map e, m.2.2.map e)

@[simp] theorem atOne_map (e : ι → κ) (x : κ → ℤ) (i : Option ι) :
    atOne x (i.map e) = atOne (fun j => x (e j)) i := by cases i <;> rfl

@[simp] theorem holds_widen (e : ι → κ) (x : κ → ℤ) (L : Rows ι) :
    holds x (widen e L) ↔ holds (fun i => x (e i)) L := by
  simp [holds, widen, Text.read_rename]

@[simp] theorem read_reindex (e : ι → κ) (x : κ → ℤ) (c : Cube ι) :
    (reindex e c).read (atCube x) = c.read (atCube (fun i => x (e i))) := by
  simp [reindex, Text.read_rename, atCube]
  rfl

theorem every_length [Fintype κ] (f : κ → Rows ι) :
    (every f).length = ∑ k, (f k).length := by
  rw [every, List.length_flatMap, Finset.sum_map_toList]

def small (L : Rows ι) (B : ℤ) : Prop := ∀ a ∈ L, a.mass ≤ B

@[simp] theorem small_ge (u : Linear ι) (B : ℤ) : small (ge u) B ↔ u.mass ≤ B := by
  simp [small, ge]

@[simp] theorem small_eqn (u v : Linear ι) (B : ℤ) :
    small (eqn u v) B ↔ u.mass + v.mass ≤ B := by
  simp [small, eqn, add_comm]

@[simp] theorem small_append (a b : Rows ι) (B : ℤ) :
    small (a++b) B ↔ small a B ∧ small b B := by
  simp [small, or_imp, forall_and]

@[simp] theorem small_every [Fintype κ] (f : κ → Rows ι) (B : ℤ) :
    small (every f) B ↔ ∀ j, small (f j) B := by
  simp [small, every]
  exact ⟨fun h i a ha => h a i ha, fun h a i => h i a⟩

@[simp] theorem small_widen (e : ι → κ) (L : Rows ι) (B : ℤ) :
    small (widen e L) B ↔ small L B := by simp [small, widen]

structure Panel (ι : Type) where
  walls : Rows ι
  cost : Cube ι

namespace Panel

def val (P : Panel ι) (x : ι → ℤ) := P.cost.read (atCube x)
def feasible (P : Panel ι) (x : ι → ℤ) := holds x P.walls
def reach (P : Panel ι) (z : ℤ) := ∃ x, P.feasible x ∧ P.val x ≤ z

end Panel

end CubicMin.Hard
