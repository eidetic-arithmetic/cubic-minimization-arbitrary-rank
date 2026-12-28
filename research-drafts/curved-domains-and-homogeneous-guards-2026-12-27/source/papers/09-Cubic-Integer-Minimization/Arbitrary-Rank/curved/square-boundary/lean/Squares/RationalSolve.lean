import Squares.Progressions

/-! Executable cubic optimization at rational height. Nonemptiness is
decided first, before the alternative of a minimum and descent. -/

namespace Squares.One.Search.Cost
open Set Cubic Curve
variable {I : Type} [Fintype I] [DecidableEq I] (G : Input I)

def rationalHeight (bd : Bool) (s : Curve) (D : ℤ) (hd : 0 < D)
    (hs : bd = false → Tall s.poly) : Method (ratSet I bd s D) G where
  structural := by
    obtain ⟨p,hp,ep⟩ := G.valid
    have e : G.run = Cubic.value p := funext ep
    rw [e,rat_eq]
    exact denominator hp bd hd hs
  point z := inferInstanceAs (Decidable (if bd then s (z .x) = D*z .t else s (z .x) ≤ D*z .t))
  path v :=
    let a := s.subst (v .x)
    let b := k D*v .t
    if h : bd = true then (a.eqRay b).iff (by simp [ratSet,atVec,h,a,b])
    else (a.le b).iff (by simp [ratSet,atVec,h,a,b])
  trial strict m := (G-const m).testRat bd s D hd hs strict

def rationalQuadratic (a b c D : ℤ) (ha : 0 < a) (hd : 0 < D) (bd : Bool) :
    Method (ratSet I bd (quadratic a b c) D) G :=
  G.rationalHeight bd (quadratic a b c) D hd (fun _ => quadratic_tall ha b c)

def solveHeight [Encodable I] (bd : Bool) (s : Curve) (D : ℤ) (hd : 0 < D)
    (hs : bd = false → Tall s.poly) : Outcome (ratSet I bd s D) G :=
  (G.rationalHeight bd s D hd hs).optimize (inhabited I bd s D hd)

def solveSquare [Encodable I] (a b c D : ℤ) (ha : 0 < a) (hd : 0 < D) (bd : Bool) :
    Outcome (ratSet I bd (quadratic a b c) D) G :=
  G.solveHeight bd (quadratic a b c) D hd (fun _ => quadratic_tall ha b c)

end Squares.One.Search.Cost
