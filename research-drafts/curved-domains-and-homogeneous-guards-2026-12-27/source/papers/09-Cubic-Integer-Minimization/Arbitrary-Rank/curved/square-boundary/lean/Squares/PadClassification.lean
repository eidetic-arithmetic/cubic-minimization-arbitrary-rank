import Squares.PadLower

/-! The least possible section degree, for either choice of domain. -/
noncomputable section
namespace Squares.Pads
open Polynomial
variable {d e : ℕ} {B : Circuit d e} {s K n : ℤ}

def SectionWith (P : MP d) (bd : Bool) (r : ℕ) :=
  ∃ v : Coord d → ℤ[X], (∀ y, paraboloid bd (fun i => eval y (v i))) ∧
    MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) v P = X ∧
    ∀ i, (v i).natDegree ≤ r

theorem exact_scale (hd : 2 ≤ d) (hs : 0 < s) (hK : 6 ≤ K) (hk : 2 ∣ K)
    (bd : Bool) (r : ℕ) : SectionWith (form B s K n) bd r ↔
    B.Accepts n ∧ Odd s ∧ (if s = 1 then 3*d else 6*d) ≤ r := by
  constructor
  · rintro ⟨v,hf,hv,hr⟩
    have ht : Feasible (unpack v) := fun y => (hf y).1
    obtain ⟨hn,ho⟩ := necessary_epi hd hs hK hk ht hv
    refine ⟨hn,ho,?_⟩
    rw [evaluate] at hv
    have hl := price_growth hs (unpack_one v) ht hv
    have he := real_degree hs hd (by omega) (unpack_one v) ht hv
    apply le_trans _ (hr (.w (pos none 0)))
    change _ ≤ ((unpack v).s.w (pos none 0)).natDegree
    rw [he]
    apply le_trans _ (Nat.mul_le_mul_left (3*d) hl)
    split <;> omega
  rintro ⟨hn,ho,hl⟩
  have lift (v : Coord d → ℤ[X]) (ht : v .t = v .x^2 + v .m^2) (y : ℤ) :
      paraboloid bd (fun i => eval y (v i)) := by
    have e : eval y (v .t) = (eval y (v .x))^2 + (eval y (v .m))^2 := by
      rw [ht,eval_add,eval_pow,eval_pow]
    exact ⟨e.ge,fun _ => e⟩
  by_cases one : s = 1
  · subst s
    simp only [ite_true,form,map_one,sub_self,map_zero,zero_mul,one_mul,add_zero] at hl ⊢
    obtain ⟨v,ht,hv,hb,_⟩ := sharp_section hd hn K
    exact ⟨v,lift v ht,hv,fun i => (hb i).trans hl⟩
  rw [ite_eq_right one] at hl
  obtain ⟨v,ht,hv,hb⟩ := odd_section hd hs ho hn K
  exact ⟨v,lift v ht,hv,fun i => (hb i).trans hl⟩

end Squares.Pads
