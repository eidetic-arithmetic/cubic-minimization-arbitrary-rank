import Squares.WeightedFinite

/-! True products on the distinguished sublattice, with a price parameter
independent of the two scaled readings. -/
noncomputable section
namespace Squares.One.Readings
open Joint
variable {I : Type} {D : Set (I → ℤ)} (S : Readings D) {d e : ℕ}
    (C : Circuit d e) (n : ℤ)

def writeAt (x m : ℤ) (p : Point d ℤ) := write (S.L.atPair x m) x p

theorem feasible (x m : ℤ) (p : Point d ℤ) : S.writeAt x m p ∈ domain D d :=
  (S.lift x m).1

variable [Fintype I]

theorem true_value (x m : ℤ) (p : Point d ℤ) (hp : p.On true)
    (hx : p.x = S.N*x) (hm : p.m = S.N*m)
    (ht : ∀ i, bump S.a S.b 0 p i = 0) :
    S.value C n (S.writeAt x m p) = C.cubic 6 n p + p.x - x := by
  let z := S.writeAt x m p
  have hx' : S.X (base z) = p.x := (S.lift x m).2.1.trans hx.symm
  have hm' : S.M (base z) = p.m := (S.lift x m).2.2.1.trans hm.symm
  have hw : S.ordinary z = p := by
    unfold ordinary
    simp only [hx',hm',← hp.2.2 rfl]
    exact view_write _ _ _ hp.1
  have hg : S.gap z = 0 := by
    unfold gap
    rw [hx',hm',hx,hm]
    exact sub_eq_zero.mpr (S.lift x m).2.2.2.1
  have hr : S.R (base z) = 0 := (S.lift x m).2.2.2.2
  have he : S.extra z = 0 := by simp [extra,hg,hw,hr,ht]
  have hz : Joint.price z = x := rfl
  have he' : S.miss z = 0 := sub_eq_zero.mpr (hx'.trans hx)
  change S.value C n z = _
  rw [value,hw,he,he',hx',hz]
  ring

theorem lifted_start (p : Fin 4 → ℤ) :
    S.value C n (S.writeAt 0 0 (start d p)) = padCost p := by
  rw [S.true_value C n _ _ _ (start_on _ _ _) (by simp [start]) (by simp [start])
      (fun i => by simp [bump,start,blank]),start_value]
  simp [start]

def solution (x : ℤ) (a : Fin d → ℤ) (r : Fin 4 → ℤ) :=
  S.writeAt x (x * code (S.N*x) a 1) { exactPoint (S.N*x) a with pad := r }

theorem solution_value {a : Fin d → ℤ} (ha : C.Solves n a)
    (h0 : ∀ t, code t a 0 = t * code t a 1) (x : ℤ) (r : Fin 4 → ℤ) :
    S.value C n (S.solution x a r) = Squares.cost e 6 a - x + padCost r := by
  let p := exactPoint (S.N*x) a
  have eq : C.cubic 6 n {p with pad := r} = C.cubic 6 n p + padCost r := by
    have hz : padCost p.pad = 0 := by simp [p,exactPoint,padCost]
    rw [Circuit.cubic,Circuit.cubic,hz]
    have he : C.energy n {p with pad := r} = C.energy n p := rfl
    rw [he]
    simp only
    ring
  have hx : p.m = S.N*(x*code (S.N*x) a 1) := (h0 _).trans (mul_assoc _ _ _)
  rw [solution,S.true_value C n x _ {p with pad := r} (exactPoint_on true (S.N*x) a) rfl hx
    (fun i => by simp [bump,p,exactPoint,products])]
  rw [eq,show C.cubic 6 n p = _ from exact_value C 6 n (S.N*x) a ha.1 ha.2]
  simp only [p,exactPoint]
  ring

end Squares.One.Readings
