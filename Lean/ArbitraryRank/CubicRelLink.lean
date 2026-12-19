import CubicRelWord
import CubicRelEquation

/-! Moving the finite equation certificate and multiplicative evaluations between ordered and algebraic fields. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois
open Polynomial


variable {ι : Type} [Fintype ι] {D d : ℕ} {f : ℕ → ℤ} {v : ι → K} {x : ι → ℝ*}

def Equation (D d : ℕ) (f : ℕ → ℤ) (x : ℝ*) : Prop :=
  (D*x)^(d+1) = ∑ i ∈ Finset.range (d+1), (f i : ℝ*) * (D*x)^i

omit [Fintype ι] in
theorem relate_equation {a : K} {y : ℝ*} (h : Rel y a) :
    Equation D d f y ↔ aeval (D * a) (relationPoly d f) = 0 := by
  simp only [relationPoly,map_sub,map_sum,map_pow,map_mul,aeval_X,aeval_C,
    algebraMap_int_eq,Int.coe_castRingHom,sub_eq_zero]
  have ht := (Corresponds.nat D).mul h
  have hp (n : ℕ) : Rel ((D*y)^n) ((D*a)^n) := by
    obtain ⟨r,hr,hr'⟩ := ht
    exact ⟨r^n,by rw [map_pow,hr],by rw [map_pow,hr',map_pow]⟩
  exact (hp _).iff (Corresponds.sum fun i _ => (Corresponds.int _).mul (hp i))

theorem word_rel (h : ∀ i, Rel (x i) (v i)) (z : ι → ℤ) :
    Rel (word x z) (word v z) := by
  choose r hr hr' using h
  exact ⟨word r z,by simp only [word,map_prod,map_zpow₀,hr],
    by simp only [word,map_prod,map_zpow₀,hr']⟩

theorem scaled_rel (h : ∀ i, Rel (x i) (v i)) (z : ι → ℤ) (D : ℕ) :
    Rel (scaled D x z) (scaled D v z) := by
  have ht : Rel ((D : ℝ*)^Fintype.card ι) ((D : K)^Fintype.card ι) := by
    simpa only [Nat.cast_pow] using Corresponds.nat (D^Fintype.card ι)
  exact ht.mul (word_rel h (-z))

theorem scaled_pos (h : ∀ i, 0 < x i) (hD : 0 < D) (z : ι → ℤ) : 0 < scaled D x z :=
  mul_pos (pow_pos (Nat.cast_pos.mpr hD) _)
    (Finset.prod_pos fun i _ => zpow_pos (h i) _)

theorem norm_eq {a : K} {y : ℝ*} (h : Rel y a) (hp : 0 < y) :
    realH ‖embed a‖ = y ∧ realC ‖embed a‖ = embed a := by
  obtain ⟨r,rfl,hr⟩ := h
  have he : 0 < r := by exact_mod_cast (show 0 < (r : ℝ*) from hp)
  have hn : ‖embed a‖ = r := by
    rw [← hr]
    change ‖(r : ℂ)‖ = r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  rw [hn]
  exact ⟨rfl,hr⟩

#print axioms relate_equation
#print axioms word_rel
#print axioms scaled_rel
#print axioms norm_eq
end CubicMin.Machine.Relation
