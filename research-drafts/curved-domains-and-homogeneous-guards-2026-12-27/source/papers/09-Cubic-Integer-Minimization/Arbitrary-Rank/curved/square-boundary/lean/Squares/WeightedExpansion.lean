import Squares.Weighted

/-! The apparent quartic is the old cubic at a different affine base plus
quadratic and linear corrections. -/
noncomputable section
namespace Squares.One.Readings
open Joint
variable {I : Type} {D : Set (I → ℤ)} (S : Readings D) {d e : ℕ}
    (C : Circuit d e) (n : ℤ)

def scaledPoint (z : Joint I d → ℤ) :=
  view z (S.a*S.X (base z)) (S.b*S.M (base z)) (S.T (base z))

def correction (a b : ℤ) (p : Point d ℤ) (i : Slot d) :=
  (a-1)*((p.s.u i)^2+(p.s.q i)^2)+(b-1)*((p.s.p i)^2+(p.s.w i)^2)

theorem column (z : Joint I d → ℤ) (i : Slot d) :
    (S.scaledPoint z).col i + correction S.a S.b (S.scaledPoint z) i =
    (S.ordinary z).col i + bump S.a S.b (S.gap z) (S.ordinary z) i := by
  simp only [Point.col,scaledPoint,ordinary,correction,bump,gap,guard,view]
  ring

theorem energies (z : Joint I d → ℤ) :
    C.energy n (S.scaledPoint z) + (∑ i, correction S.a S.b (S.scaledPoint z) i) =
    C.energy n (S.ordinary z) + ∑ i, bump S.a S.b (S.gap z) (S.ordinary z) i := by
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => S.column z i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at a
  have he : (S.scaledPoint z).s = (S.ordinary z).s := rfl
  rw [Circuit.energy,Circuit.energy,Circuit.core,Circuit.core,he]
  linarith only [a]

def adjust [Fintype I] (z : Joint I d → ℤ) :=
  36*((∑ i, correction S.a S.b (S.scaledPoint z) i) + (∑ i, (S.R (base z) i)^2) +
    (S.miss z)^2) + S.a*S.X (base z) - Joint.price z

theorem expansion [Fintype I] (z : Joint I d → ℤ) :
    S.value C n z = C.cubic 6 n (S.scaledPoint z) + S.adjust z := by
  have he : (S.scaledPoint z).pad = (S.ordinary z).pad := rfl
  have hx : (S.scaledPoint z).x = S.a*S.X (base z) := rfl
  have hy : (S.ordinary z).x = S.X (base z) := rfl
  rw [value,adjust,extra,Circuit.cubic,Circuit.cubic,hx,hy,he]
  linarith only [S.energies C n z]

end Squares.One.Readings
