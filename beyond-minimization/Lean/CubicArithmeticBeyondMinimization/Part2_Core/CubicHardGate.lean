import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardOrders

/-! A product constraint can be checked at switch one and deactivated at switch zero. -/

set_option autoImplicit false
namespace CubicMin.Hard



open Trip

structure Args (ι : Type) where
  a : ι
  b : ι
  c : ι

namespace Args

variable {ι κ : Type}
def map (g : Args ι) (x : ι → κ) : Args κ := ⟨x g.a, x g.b, x g.c⟩
def test (v : Args ℤ) := v.a * v.b = v.c
def within (v : Args ℤ) (j : ℕ) := |v.a| ≤ big j ∧ |v.b| ≤ big j ∧ |v.c| ≤ big j

end Args

namespace Gate

abbrev Site := Option (Port × Pin)
abbrev Order := Option (Port × Line)

def input (g : Args ℤ) (s : ℤ) : Port → ℤ
  | .sum => g.a + g.b
  | .left => g.a
  | .right => g.b
  | .inc => g.c + s
  | .out => g.c
  | .unit => s

def pin (y : Site → ℤ) (k : Port) (p : Pin) := y (some (k,p))
def good (y : Site → ℤ) := ∀ k, Socket.good (pin y k)
def value (y : Site → ℤ) := ∑ k, Socket.toll (pin y k)

def linked (j : ℕ) (g : Args ℤ) (s : ℤ) (y : Site → ℤ) : Prop :=
  (∀ k, Socket.links j (input g s k) (pin y k)) ∧
    readout (fun k => pin y k .t) = modulus j * y none

def put (j : ℕ) (Y : Port → Wire) (d : ℤ) : Site → ℤ
  | none => d
  | some (k,i) => Socket.put j (Y k) i

variable {j : ℕ} {g : Args ℤ} {y : Site → ℤ}

theorem nonneg (h : good y) : 0 ≤ value y :=
  Finset.sum_nonneg fun k _ => Socket.toll_nonneg (h k)

theorem sound (hb : g.within j) (h : good y) (hl : linked j g 1 y)
    (hv : value y = 0) : g.test := by
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Socket.toll_nonneg (h k))).mp hv
  apply (product_iff hb.1 hb.2.1 hb.2.2).mp
  refine ⟨fun k => Socket.wire (pin y k),y none,?_,hl.2⟩
  intro k
  have he : entry g.a g.b g.c k = input g 1 k := by cases k <;> rfl
  rw [he]
  exact Socket.sound (h k) (hl.1 k) (hs k (Finset.mem_univ k))

theorem realize {s : ℤ} {Y : Port → Wire} {d : ℤ}
    (hY : ∀ k, (Y k).live (modulus j) (input g s k))
    (hd : readout (fun k => (Y k).t) = modulus j * d) :
    good (put j Y d) ∧ linked j g s (put j Y d) ∧ value (put j Y d) = 0 := by
  have h := fun k => Socket.complete (hY k)
  exact ⟨fun k => (h k).1, ⟨fun k => (h k).2.1, hd⟩,
    Finset.sum_eq_zero fun k _ => (h k).2.2⟩

theorem complete (hb : g.within j) (h : g.test) :
    ∃ y, good y ∧ linked j g 1 y ∧ value y = 0 := by
  obtain ⟨Y,d,hY,hd⟩ := (product_iff hb.1 hb.2.1 hb.2.2).mpr h
  refine ⟨put j Y d, realize ?_ hd⟩
  intro k
  rw [show input g 1 k = entry g.a g.b g.c k by cases k <;> rfl]
  exact hY k

def idle (j : ℕ) : Site → ℤ := put j (fun _ => ⟨⟨0,0,0⟩,0,0⟩) 0

theorem inactive (j : ℕ) :
    good (idle j) ∧ linked j ⟨0,0,0⟩ 0 (idle j) ∧ value (idle j) = 0 := by
  unfold idle
  apply realize
  · intro k
    cases k <;> simp [Wire.live, Wire.linear, input, scale, nn, tr, norm]
  · simp [readout]

end Gate

end CubicMin.Hard
