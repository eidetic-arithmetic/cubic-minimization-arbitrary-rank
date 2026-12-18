import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardGate

/-! The rows, requests and objective contribution of a single multiplication. -/

set_option autoImplicit false
namespace CubicMin.Hard



namespace Gate

variable {ι : Type} (p : Site → ι) (g : Args ι) (s : ι) (j : ℕ)

def coords (k : Port) (r : Pin) := p (some (k,r))

def arg : Port → Linear ι
  | .sum => lin g.a + lin g.b
  | .left => lin g.a
  | .right => lin g.b
  | .inc => lin g.c + lin s
  | .out => lin g.c
  | .unit => lin s

def totalT : Linear ι :=
  let t := fun k => lin (coords p k .t)
  t .sum - t .left - t .right - t .inc + t .out + t .unit

noncomputable def rows : Rows ι := every fun k => Socket.rows (coords p k)
noncomputable def fee : Cube ι := Text.total fun k => Socket.fee (coords p k)

def orders : Order → Request ι
  | none => byMod j (lin (p none)) (totalT p)
  | some (k,l) => Socket.orders j (coords p k) (arg g s k) l

theorem read_arg (x : ι → ℤ) (k : Port) :
    (arg g s k).read (atOne x) = input (g.map x) (x s) k := by
  cases k <;> rfl

theorem arg_mass (k : Port) : (arg g s k).mass ≤ 2 := by
  cases k <;> simp [arg, lin]

theorem read_totalT (x : ι → ℤ) :
    (totalT p).read (atOne x) = readout (fun k => x (coords p k .t)) := by
  simp [totalT, readout]

theorem holds_rows (x : ι → ℤ) : holds x (rows p) ↔ good (fun i => x (p i)) := by
  simp only [rows, holds_every, Socket.holds_rows]
  rfl

theorem read_fee (x : ι → ℤ) : (fee p).read (atCube x) = value (fun i => x (p i)) := by
  simp only [fee, Text.read_total, Socket.read_fee]
  rfl

theorem exact_orders (x : ι → ℤ) : (∀ l, (orders p g s j l).exactAt x) ↔
    linked j (g.map x) (x s) (fun i => x (p i)) := by
  have h (k : Port) :
      (∀ l, (orders p g s j (some (k,l))).exactAt x) ↔
        Socket.links j (input (g.map x) (x s) k) (fun r => x (coords p k r)) := by
    simp only [orders, Socket.exact_orders, read_arg]
  have h' : (orders p g s j none).exactAt x ↔
      readout (fun k => x (coords p k .t)) = modulus j * x (p none) := by
    simp only [orders, exact_byMod, read_totalT, read_lin]
  constructor
  · intro ha
    exact ⟨fun k => (h k).mp (fun _ => ha _), h'.mp (ha none)⟩
  · rintro ⟨ha,hb⟩ (_|⟨k,l⟩)
    · exact h'.mpr hb
    · exact (h k).mpr (ha k) l

theorem orders_size (l : Order) : (orders p g s j l).depth = j+1 ∧
    (orders p g s j l).src.mass ≤ 4 ∧ (orders p g s j l).dst.mass ≤ 6 := by
  rcases l with _|⟨k,l⟩
  · simp [orders, byMod, totalT, lin]
  · have := Socket.orders_bound j (coords p k) (arg g s k) (arg_mass g s k) l
    exact ⟨this.1,this.2.1,le_trans this.2.2 (by decide)⟩

theorem card_port : Fintype.card Port = 6 := by decide

theorem rows_length : (rows p).length = 24 := by
  have he (k : Port) : (Socket.rows (coords p k)).length = 4 := rfl
  simp only [rows, every_length, he, Finset.sum_const, Finset.card_univ, card_port]
  rfl

theorem small_rows {B : ℤ} (h : 4 ≤ B) : small (rows p) B :=
  (small_every _ _).mpr fun _ => Socket.small_rows _ h

theorem mass_fee : (fee p).mass = 72 := by
  simp [fee, Socket.mass_fee, card_port]

theorem card_site : Fintype.card Site = 49 := by
  simp [Site, Fintype.card_prod, card_port, show Fintype.card Pin = 8 by decide]

theorem card_order : Fintype.card Order = 31 := by
  simp [Order, Fintype.card_prod, card_port, show Fintype.card Line = 5 by decide]

end Gate

end CubicMin.Hard
