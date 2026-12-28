import Squares.PadPolynomial

/-! Sections at odd scales by composing the original unpadded section
with a quadratic and filling only the last four slots. -/
noncomputable section
namespace Squares.Pads
open Polynomial
variable {d e : ℕ} {B : Circuit d e} {s K n : ℤ}

theorem plain (hd : 2 ≤ d) (hn : B.Accepts n) (K : ℤ) :
    ∃ z : Point d ℤ[X], z.s.v (.data .one) = 1 ∧ z.t = z.x^2+z.m^2 ∧
      z.pad = (fun _ => 0) ∧ B.cubic (K : ℤ[X]) (n : ℤ[X]) z = X ∧
      ∀ i, (pack z i).natDegree ≤ 3*d := by
  obtain ⟨a,hin,hg⟩ := hn
  let a' := fun i => (a i : ℤ[X])
  refine ⟨sectionPoint e (K : ℤ[X]) a' X,rfl,rfl,rfl,?_,(section_degree e K a hd).1⟩
  apply right_inverse
  · exact congrArg (fun t : ℤ => (t : ℤ[X])) hin
  intro j
  have hm (i : Entry d) : entries a' i = ((entries a i : ℤ) : ℤ[X]) := by
    cases i <;> simp [entries,a']
  have hj := congrArg (Int.castRingHom ℤ[X]) (hg j)
  simpa [Circuit.lin,map_sum,hm] using hj

theorem pack_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (p : Point d R) (i : Coord d) : pack (p.map f) i = f (pack p i) := by cases i <;> rfl

theorem odd_section (hd : 2 ≤ d) (hs : 0 < s) (ho : Odd s) (hn : B.Accepts n) (K : ℤ) :
    ∃ z : Coord d → ℤ[X], z .t = z .x^2 + z .m^2 ∧
      MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) z (form B s K n) = X ∧
      ∀ i, (z i).natDegree ≤ 6*d := by
  obtain ⟨r,q,hr,hq,he⟩ := pad_lift hs ho
  obtain ⟨w,h₁,ht,hp,hv,hdeg⟩ := plain hd hn K
  let f := compRingHom (-q)
  let z := w.map f
  let v := { z with pad := r }
  have h : v.s.v (.data .one) = 1 := by change f _ = 1; rw [h₁,map_one]
  have tr : trim v = z := by
    have hz : z.pad = fun _ => 0 := by simp [z,Point.map,hp,Function.comp_def]
    simp only [trim,v,← hz]
  refine ⟨pack v,?_,?_,fun i => ?_⟩
  · change f w.t = (f w.x)^2 + (f w.m)^2
    rw [ht,map_add,map_pow,map_pow]
  · rw [evaluate,unpack_pack v h,scaled,tr]
    have eq : B.cubic (K : ℤ[X]) (n : ℤ[X]) z = -q := by
      have hh := congrArg f hv
      rw [map_cubic,map_intCast,map_intCast] at hh
      exact hh.trans X_comp
    rw [eq,show v.pad = r from rfl,he]
    ring
  have big (j) : (pack z j).natDegree ≤ 6*d := by
    rw [show z = _ from rfl,pack_map]
    change ((pack w j).comp (-q)).natDegree ≤ _
    rw [natDegree_comp,natDegree_neg]
    exact (Nat.mul_le_mul (hdeg j) hq).trans (by omega)
  cases i with
  | pad i => exact (hr i).trans (by omega)
  | x => exact big .x
  | m => exact big .m
  | t => exact big .t
  | v i => exact big (.v i)
  | p i => exact big (.p i)
  | u i => exact big (.u i)
  | q i => exact big (.q i)
  | w i => exact big (.w i)

theorem iff_odd (hd : 2 ≤ d) (hs : 0 < s) (hK : 6 ≤ K) (hk : 2 ∣ K) :
    PolySection (form B s K n) ↔ B.Accepts n ∧ Odd s := by
  refine ⟨necessary hd hs hK hk,?_⟩
  rintro ⟨hn,ho⟩
  obtain ⟨z,ht,hv,_⟩ := odd_section hd hs ho hn K
  exact ⟨z,ht,hv⟩

end Squares.Pads
