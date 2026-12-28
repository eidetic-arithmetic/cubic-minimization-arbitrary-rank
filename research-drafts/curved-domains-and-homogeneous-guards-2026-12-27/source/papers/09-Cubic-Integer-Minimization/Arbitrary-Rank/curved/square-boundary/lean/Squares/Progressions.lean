import Squares.Routes
import Squares.Ceiling
import Squares.SolveEpi

/-! Preserve every residue class for an inequality and exactly those
of zero offset for the equality. The point search stays on the original
lattice, including signed abscissas. -/

namespace Squares.One.Search.Cost
open Set Cubic Curve
variable {I : Type}

def progression (I : Type) (a D : ℤ) : Route (Var I) (Var I) where
  run z := join (a+D*z .x) (z .t) (fun i => z (.free i))
  affine := ⟨stride a D,stride_degree a D,(funext (stride_eval a D)).symm⟩

theorem progression_eq (a D : ℤ) :
    (progression I a D).run = Lattice.point (stride a D) :=
  (funext (stride_eval a D)).symm

def ratSet (I : Type) (bd : Bool) (s : Curve) (D : ℤ) : Set (Var I → ℤ) :=
  {z | if bd then s (z .x) = D*z .t else s (z .x) ≤ D*z .t}

theorem rat_eq (I : Type) (bd : Bool) (s : Curve) (D : ℤ) :
    ratSet I bd s D = rational I bd s.poly D := by
  ext z
  simp [ratSet,rational]

theorem inhabited_iff (I : Type) (bd : Bool) (s : Curve) {D : ℤ} (hd : 0 < D) :
    (ratSet I bd s D).Nonempty ↔ ∃ a : Ico 0 D, bd = true → s.offset a D = 0 := by
  rw [rat_eq,partition _ _ _ hd]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hz
    refine ⟨⟨a,ha⟩,?_⟩
    rw [piece_eq I bd ha (s.rounded a hd)] at h
    split at h
    · assumption
    exact False.elim h
  rintro ⟨a,ha⟩
  obtain ⟨z,hz⟩ := region_nonempty I bd (s.ceiling a D hd).poly
  refine ⟨Lattice.point (stride a D) z,mem_biUnion a.property ?_⟩
  rw [piece_eq I bd a.property (s.rounded a hd),ite_eq_left ha]
  exact ⟨z,hz,rfl⟩

def inhabited (I : Type) (bd : Bool) (s : Curve) (D : ℤ) (hd : 0 < D) :
    Decidable (ratSet I bd s D).Nonempty :=
  decidable_of_iff _ (inhabited_iff I bd s hd).symm

variable [Fintype I] [DecidableEq I] (G : Input I) (bd : Bool) (s : Curve)

def integral (hs : bd = false → Tall s.poly) (strict : Bool) :
    Seek (Nice strict (region I bd s.poly) G.run) :=
  if h : bd = false then
    ((G.epigraph s (hs h)).nice strict).iff (by simp [h,epiSet,region])
  else ((G.graph s).nice strict).iff (by
    have e : bd = true := Bool.eq_true_of_not_eq_false h
    simp [e,graphSet,region])

def pieceTrial (D : ℤ) (hd : 0 < D) (hs : bd = false → Tall s.poly)
    (strict : Bool) (a : Set.Ico 0 D) :
    Seek (Nice strict (piece I bd s.poly D a) G.run) :=
  let R := progression I a D
  if h : bd = true → s.offset a D = 0 then
    ((G.after R).integral bd (s.ceiling a D hd)
      (fun e => (s.rounded a hd).tall (hs e)) strict).iff (by
        rw [piece_eq I bd a.property (s.rounded a hd),ite_eq_left h,← progression_eq]
        exact nice_image _ _ (by rw [progression_eq]; exact (stride_injective a D hd).injOn))
  else (nice_empty strict G.run).iff (by rw [piece_eq I bd a.property (s.rounded a hd),ite_eq_right h])

def testRat (D : ℤ) (hd : 0 < D) (hs : bd = false → Tall s.poly) (strict : Bool) :
    Seek (Nice strict (ratSet I bd s D) G.run) :=
  (Seek.all (G.pieceTrial bd s D hd hs strict)).iff (by
    rw [rat_eq,partition _ _ _ hd,nice_union (finite_Ico _ _)])

end Squares.One.Search.Cost
