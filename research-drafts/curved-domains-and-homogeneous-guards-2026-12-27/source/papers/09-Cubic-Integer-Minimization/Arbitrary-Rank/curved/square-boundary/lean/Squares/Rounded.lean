import Squares.Tall

/-!
An exact integral bottom on each abscissa residue. The rounding offset is
constant. A nonzero offset discards the entire class for equality.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

structure Rounded (s q : ℤ[X]) (D a δ : ℤ) : Prop where
  pos : 0 < D
  lo : 0 ≤ δ
  hi : δ < D
  eq : ∀ x : ℤ, D*eval x q = eval (a+D*x) s + δ

namespace Rounded
variable {s q : ℤ[X]} {D a δ : ℤ}

theorem exists_on (s : ℤ[X]) (a : ℤ) (h : 0 < D) : ∃ q δ, Rounded s q D a δ := by
  let δ := (-eval a s) % D
  have e : D*(-((-eval a s)/D)) = eval a (s+C δ) := by
    rw [eval_add,eval_C]
    unfold δ
    linarith only [Int.emod_add_mul_ediv (-eval a s) D]
  obtain ⟨q,hq⟩ := clear_den 1 e
  exact ⟨q,δ,h,Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h,fun x => by
    simpa only [one_mul,eval_add,eval_C] using hq x⟩

theorem inequality (h : Rounded s q D a δ) (x t : ℤ) :
    eval (a+D*x) s ≤ D*t ↔ eval x q ≤ t := by
  constructor
  · intro ht
    by_contra! bad
    have e := mul_le_mul_of_nonneg_left (show t+1 ≤ eval x q by omega) h.pos.le
    linarith only [h.hi,e,h.eq x,ht]
  intro ht
  linarith only [mul_le_mul_of_nonneg_left ht h.pos.le,h.eq x,h.lo]

theorem equality (h : Rounded s q D a δ) (x t : ℤ) :
    eval (a+D*x) s = D*t ↔ δ = 0 ∧ t = eval x q := by
  constructor
  · intro ht
    have he := (h.inequality x t).mp ht.le
    have low := mul_le_mul_of_nonneg_left he h.pos.le
    have e : δ = 0 := by linarith only [low,h.eq x,ht,h.lo]
    exact ⟨e,mul_left_cancel₀ h.pos.ne' (by linarith only [e,h.eq x,ht])⟩
  rintro ⟨h₀,rfl⟩
  linarith only [h₀,h.eq x]

theorem tall (h : Rounded s q D a δ) (hs : Tall s) : Tall q := by
  obtain ⟨c,hc,hg⟩ := hs
  have hD : 0 < (D : ℚ) := by exact_mod_cast h.pos
  have inj : Function.Injective (fun x => a+D*x) :=
    fun _ _ e => mul_left_cancel₀ h.pos.ne' (add_left_cancel e)
  refine ⟨c/(4*D),by positivity,?_⟩
  filter_upwards [inj.tendsto_cofinite.eventually hg,PolySeq.large (2*|(a : ℚ)|)]
    with x hx ha
  have ge : |(x : ℚ)| ≤ |(D : ℚ)*x| := by
    rw [abs_mul,abs_of_pos hD]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ D from h.pos))
  have half : |(x : ℚ)|/2 ≤ |((a+D*x : ℤ) : ℚ)| := by
    push_cast
    have triangle := abs_sub_abs_le_abs_sub ((D : ℚ)*x) (-(a : ℚ))
    rw [abs_neg,sub_neg_eq_add,add_comm _ (a : ℚ)] at triangle
    linarith only [triangle,ha,ge]
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) half 2) hc.le
  have e : (D : ℚ)*(eval x q : ℤ) = (eval (a+D*x) s : ℤ) + (δ : ℚ) := by
    exact_mod_cast h.eq x
  have hd : (0 : ℚ) ≤ δ := by exact_mod_cast h.lo
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [sq,e,hd,hx]

end Rounded
end Squares.One
