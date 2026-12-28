import Squares.PadImages
import Squares.Flat

/-! The rescaled cubic is still multivariate of total degree at most three.
On the negative targets, the existence of an integral polynomial section
already forces an odd scale. -/
noncomputable section
namespace Squares.Pads
open MvPolynomial
variable {d e : ℕ}

def form (B : Circuit d e) (s K n : ℤ) : MP d :=
  C s * B.form K n + C (1-s) * padCost (unpack X : Point d (MP d)).pad

theorem degree (B : Circuit d e) (s K n : ℤ) : (form B s K n).totalDegree ≤ 3 := by
  have pad : (padCost (unpack X : Point d (MP d)).pad).totalDegree ≤ 3 := by
    apply totalDegree_finsetSum_le
    intro i _
    rw [pow_two]
    apply (totalDegree_mul _ _).trans
    change (X (Coord.pad (d := d) i) : MP d).totalDegree +
      (X (Coord.pad (d := d) i) : MP d).totalDegree ≤ 3
    rw [totalDegree_X]
    decide
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact form_degree B K n)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact pad)

theorem evaluate {R : Type} [CommRing R] (B : Circuit d e) (s K n : ℤ) (v : Coord d → R) :
    eval₂Hom (Int.castRingHom R) v (form B s K n) =
      scaled B (s : R) (K : R) (n : R) (unpack v) := by
  rw [form,map_add,map_mul,map_mul,form_eval₂,eval₂Hom_C,eval₂Hom_C,expand,Circuit.cubic]
  have he : eval₂Hom (Int.castRingHom R) v (padCost (unpack X : Point d (MP d)).pad) =
      padCost (unpack v).pad := by
    simp [padCost,unpack]
  rw [he]
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_one]
  ring

theorem map_scaled {R T : Type} [CommRing R] [CommRing T] (B : Circuit d e)
    (f : R →+* T) (s K n : R) (p : Point d R) :
    f (scaled B s K n p) = scaled B (f s) (f K) (f n) (p.map f) := by
  have ht : (trim p).map f = trim (p.map f) := by simp [Point.map,trim,Function.comp_def]
  simp only [scaled,map_add,map_mul,map_cubic,ht,padCost,map_sum,map_pow]
  rfl

variable {B : Circuit d e} {s K n : ℤ}

def Feasible (z : Point d (Polynomial ℤ)) :=
  ∀ y, (z.x.eval y)^2 + (z.m.eval y)^2 ≤ z.t.eval y

theorem from_eq {z : Point d (Polynomial ℤ)} (h : z.t = z.x^2 + z.m^2) : Feasible z := by
  intro y
  rw [h,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_pow]

theorem specialization (z : Point d (Polynomial ℤ)) (h : z.s.v (.data .one) = 1)
    (ht : Feasible z)
    (hv : scaled B (s : Polynomial ℤ) (K : Polynomial ℤ) (n : Polynomial ℤ) z = Polynomial.X)
    (y : ℤ) : z.map (Polynomial.evalRingHom y) ∈ level B s K n false {y} := by
  let f := Polynomial.evalRingHom y
  refine ⟨⟨by simp [Point.map,Table.map,h],ht y,by simp⟩,Set.mem_singleton_iff.mpr ?_⟩
  have e := congrArg f hv
  rw [map_scaled] at e
  simpa [f] using e

theorem necessary_epi (hd : 2 ≤ d) (hs : 0 < s) (hK : 6 ≤ K) (hk : 2 ∣ K)
    {v : Coord d → Polynomial ℤ} (ht : Feasible (unpack v))
    (hv : eval₂Hom (Int.castRingHom (Polynomial ℤ)) v (form B s K n) = Polynomial.X) :
    B.Accepts n ∧ Odd s := by
  rw [evaluate] at hv
  let z := unpack v
  let g (y : ℤ) := z.map (Polynomial.evalRingHom y)
  have all (y) : g y ∈ level B s K n false {y} :=
    specialization z (unpack_one v) ht hv y
  have hn := (image (B := B) hd hK hs n (-1) false).mp ⟨_,all (-1)⟩
  refine ⟨hn.resolve_left (by decide),?_⟩
  by_contra ho
  rw [Int.odd_iff] at ho
  have hx := all (-1)
  have hy := all (-3)
  have ex : scaled B s K n (g (-1)) = -1 := hx.2
  have ey : scaled B s K n (g (-3)) = -3 := hy.2
  have hcp (p : Polynomial ℤ) : 2 ∣ p.eval (-1) - p.eval (-3) :=
    Polynomial.sub_dvd_eval_sub (-1) (-3) p
  have hf := parity hd hK hs (by omega) hx.1 hy.1
    (ex.trans_lt (by decide : (-1:ℤ) < 0)) (ey.trans_lt (by decide : (-3:ℤ) < 0))
    (hcp (z.s.v (.lift .one))) (fun i => hcp (z.pad i)) hk
  rw [ex,ey] at hf
  exact (by decide : ¬ (4 : ℤ) ∣ -1 - -3) hf

theorem necessary (hd : 2 ≤ d) (hs : 0 < s) (hK : 6 ≤ K) (hk : 2 ∣ K)
    (h : PolySection (form B s K n)) : B.Accepts n ∧ Odd s := by
  obtain ⟨v,ht,hv⟩ := h
  exact necessary_epi hd hs hK hk (from_eq (z := unpack v) ht) hv

end Squares.Pads
