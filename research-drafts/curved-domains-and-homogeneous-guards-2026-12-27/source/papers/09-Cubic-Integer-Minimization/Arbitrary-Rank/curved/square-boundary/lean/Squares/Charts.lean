import Squares.Clean

/-! Computable chart certificates for full graphs, columns and finite bands. -/

namespace Squares.One.Search
open Polynomial Set Curve Sheet Cubic
variable {I : Type} [Fintype I] [DecidableEq I]

def Seek.onlyIf {P : Prop} (strict : Bool) (s : Seek P) : Seek (strict = true → P) :=
  if h : strict = true then s.iff (by simp [h])
  else (Seek.check True).iff (by simp [h])

def Family.tight (Q : Family I) : Seek Q.Proper :=
  (((k 0).lt (Q.determinant*Q.determinant)).both Q.growthSearch).iff (by
    have e : (∀ x ≥ 0, k 0 x < (Q.determinant * Q.determinant) x) ↔
        (∀ x ≥ 0, Q.determinant x ≠ 0) := by
      simp only [k_run,prod_run,mul_self_pos]
    rw [e]
    exact ⟨fun ⟨r,h⟩ => (Q.proper_iff r).mpr h,
      fun h => ⟨h.regular Q,h.growth Q⟩⟩)

namespace Cost
variable (G : Input I) (h : Core G.base) (strict : Bool) (s : Curve)

def testChart (x t : Curve) (hi : Function.Injective fun n => (x n,t n)) :
    Seek (Clean strict (sheet h) (chart x.poly t.poly)) :=
  let Q := G.onBase h x t
  (Q.positive.both (Seek.onlyIf strict Q.tight)).iff (clean_chart hi Q (G.base_val h x t))

def testGraph : Seek (Clean strict (sheet h) (graph s.poly)) :=
  let a := G.testChart h strict var s (by intro x y e; exact congrArg Prod.fst e)
  let b := G.testChart h strict (-var) (s.subst (-var)) (by
    intro x y e
    simpa using congrArg Prod.fst e)
  (a.both b).iff (by
    have eq : graph s.poly = chart var.poly s.poly ∪ chart (-var).poly (s.subst (-var)).poly := by
      ext ⟨x,t⟩
      constructor
      · intro e
        change t = eval x s.poly at e
        subst t
        rcases le_total 0 x with hx|hx
        · exact Or.inl ⟨x,hx,by simp⟩
        exact Or.inr ⟨-x,neg_nonneg.mpr hx,by simp⟩
      rintro (⟨n,_,e⟩|⟨n,_,e⟩) <;> rw [← e] <;> simp [Sheet.graph]
    rw [eq,clean_union])

def testColumn (a : ℤ) : Seek (Clean strict (sheet h) (column s.poly a)) :=
  (G.testChart h strict (k a) (k (s a)+var) (by
    intro x y e
    simpa using congrArg Prod.snd e)).iff (by
    have eq : column s.poly a = chart (k a).poly (k (s a)+var).poly := by
      ext ⟨x,t⟩
      constructor
      · rintro ⟨e,hx⟩
        change x = a at hx
        subst x
        change eval a s.poly ≤ t at e
        rw [eval_poly] at e
        exact ⟨t-s a,show 0 ≤ t-s a from sub_nonneg.mpr e,by simp⟩
      rintro ⟨n,hn,e⟩
      rw [← e]
      simp [column,epi,show 0 ≤ n from hn]
    rw [eq])

def testBand (P : ℤ) : Seek (Clean strict (sheet h) (band s.poly P)) :=
  (Seek.all fun a : Set.Ico 0 P => G.testGraph h strict (s+k a)).iff (by
    have e (a : ℤ) : (s+k a).poly = s.poly + C a := poly_ext fun _ => by simp
    simp only [e,band,clean_biUnion (finite_Ico 0 P)])

def testColumns (N : ℤ) : Seek (Clean strict (sheet h) (⋃ x ∈ Icc (-N) N, column s.poly x)) :=
  (Seek.all fun a : Set.Icc (-N) N => G.testColumn h strict s a).iff
    (clean_biUnion (finite_Icc (-N) N) _).symm

end Cost
end Squares.One.Search
