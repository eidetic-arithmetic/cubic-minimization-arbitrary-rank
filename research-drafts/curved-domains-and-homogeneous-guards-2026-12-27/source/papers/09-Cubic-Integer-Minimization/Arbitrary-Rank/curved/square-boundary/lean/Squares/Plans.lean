import Squares.Prices
import Squares.RationalSolve

/-! Reusable certificates for a domain. Once its coordinates have been
found the same plan can handle any number of costs and thresholds. -/

namespace Squares.One.Search
open Set Curve Cubic
variable {J I : Type} {D : Set (J → ℤ)} {E : Set (I → ℤ)}

structure Plan (D : Set (I → ℤ)) where
  inhabited : Decidable D.Nonempty
  test : ∀ (F : Cost I) (strict : Bool), Seek (Nice strict D F.run)

def Plan.empty (I : Type) : Plan (∅ : Set (I → ℤ)) where
  inhabited := .isFalse (by simp)
  test F strict := nice_empty strict F.run

def Plan.move (P : Plan D) (g : Route J I) (hi : D.InjOn g.run) (e : g '' D = E) :
    Plan E where
  inhabited :=
    let _ := P.inhabited
    decidable_of_iff D.Nonempty (by rw [← e,image_nonempty])
  test F strict := (P.test (F.after g) strict).iff (by rw [← e]; exact nice_image F g hi)

def Plan.parabola (I : Type) [Fintype I] [DecidableEq I]
    (bd : Bool) (a b c D : ℤ) (ha : 0 < a) (hd : 0 < D) :
    Plan (Cost.ratSet I bd (Cost.quadratic a b c) D) where
  inhabited := Cost.inhabited _ _ _ _ hd
  test F strict := F.testRat bd (Cost.quadratic a b c) D hd
    (fun _ => Cost.quadratic_tall ha b c) strict

def halfSet (I : Type) : Set (Var I → ℤ) := {z | 0 ≤ z .x ∧ z .t = 0}

def Plan.half (I : Type) [Fintype I] [DecidableEq I] : Plan (halfSet I) where
  inhabited := .isTrue ⟨join 0 0 0,le_refl 0,rfl⟩
  test F strict :=
    F.onRegion (R := {b | 0 ≤ b.1 ∧ b.2 = 0}) ⟨(0,0),le_refl 0,rfl⟩ strict fun h =>
      (F.testChart h strict var (k 0) (by intro u v e; exact congrArg Prod.fst e)).iff (by
        have e : Sheet.chart var.poly (k 0).poly = {b | 0 ≤ b.1 ∧ b.2 = 0} := by
          ext ⟨x,t⟩
          constructor
          · rintro ⟨n,hn,e⟩
            rw [← e]; simp [show 0 ≤ n from hn]
          rintro ⟨hx,ht⟩
          exact ⟨x,hx,by simp [show t=0 from ht]⟩
        rw [e])

end Squares.One.Search
