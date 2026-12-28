import Squares.Integral

/-!
The comparisons of any two candidate values stabilize. Along the
remaining integer progressions, integrality of a vector is periodic.
One winning formula then supplies both a vector and its polynomial cost.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

variable {I : Type}

theorem Formula.Fits.transfer {F : Formula I} {x y : ℤ} {z : I → ℤ} (h : F.Fits x z)
    (he : F.d ∣ y-x) : ∃ w, F.Fits y w := by
  have e (i : I) : F.d ∣ eval y (F.num i) := by
    have h1 := he.trans (sub_dvd_eval_sub y x (F.num i))
    exact (dvd_sub_left (show F.d ∣ eval x (F.num i) from ⟨_,(h i).symm⟩)).mp h1
  choose w hw using e
  exact ⟨w,fun i => (hw i).symm⟩

variable [Fintype I] {G : Matrix I I ℤ[X]} {b : I → ℤ[X]} {d : ℤ}

def Formula.delta (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) (F J : Formula I) :=
  C (J.d^2) * F.score G b d - C (F.d^2) * J.score G b d

theorem cost_comparison (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ)
    {x : ℤ} {F J : Formula I} {z w : I → ℤ} (hf : F.Fits x z) (hj : J.Fits x w) :
    eval x (Formula.delta G b d F J) < 0 ↔ cost G b d x z < cost G b d x w := by
  rw [Formula.delta,eval_sub,eval_mul,eval_mul,eval_C,eval_C,hf.score,hj.score,
    sub_neg,mul_left_comm (J.d^2),mul_lt_mul_iff_right₀ (pow_pos F.pos 2),
    mul_lt_mul_iff_right₀ (pow_pos J.pos 2)]

def CandidateList (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) :=
  ∃ S : Set (Formula I), S.Finite ∧
    ∀ᶠ x in atTop, ∃ z, Optimal G b d x z ∧ ∃ F ∈ S, F.Fits x z

def Progressions (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (d : ℤ) :=
  ∃ P : ℤ, 0 < P ∧ ∀ᶠ x in atTop, ∃ F : Formula I, ∀ y ≥ x, P ∣ y-x →
    ∃ z, Optimal G b d y z ∧ F.Fits y z ∧
      F.d^2 * cost G b d y z = eval y (F.score G b d)

theorem stable (p : ℤ[X]) :
    ∀ᶠ x in atTop, ∀ y ≥ x, eval y p < 0 ↔ eval x p < 0 := by
  obtain ⟨b,h⟩ := eventually_negative p
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨a,fun x hx y hy =>
    (ha _ (hx.trans hy)).trans (ha _ hx).symm⟩

theorem CandidateList.select (h : CandidateList G b d) (hd : 0 < d) :
    Progressions G b d := by
  classical
  obtain ⟨S,hS,hwin⟩ := h
  let P := ∏ F ∈ hS.toFinset, F.d
  have hP (F : Formula I) (hf : F ∈ S) : F.d ∣ P :=
    Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hf)
  have cmp : ∀ᶠ x in atTop, ∀ F ∈ S, ∀ J ∈ S, ∀ y ≥ x,
      eval y (Formula.delta G b d F J) < 0 ↔ eval x (Formula.delta G b d F J) < 0 :=
    hS.eventually_all.mpr fun _ _ => hS.eventually_all.mpr fun _ _ => stable _
  obtain ⟨a,ha⟩ := eventually_atTop.mp hwin
  refine ⟨P,Finset.prod_pos fun F _ => F.pos,?_⟩
  filter_upwards [cmp,eventually_ge_atTop a] with x hx hxa
  obtain ⟨z,hz,F,hf,fit⟩ := ha x hxa
  refine ⟨F,fun y hy he => ?_⟩
  obtain ⟨u,hu⟩ := fit.transfer ((hP F hf).trans he)
  refine ⟨u,?_,hu,(hu.score G b d).symm⟩
  obtain ⟨w,hw,J,hj,jfit⟩ := ha y (hxa.trans hy)
  obtain ⟨v,hv⟩ := jfit.transfer ((hP J hj).trans (by rw [← neg_sub]; exact dvd_neg.mpr he))
  rw [optimal_iff G b hd] at hz hw ⊢
  intro t
  apply le_trans _ (hw t)
  exact not_lt.mp (fun he' => (hz v).not_gt ((cost_comparison G b d hv fit).mp
    ((hx J hj F hf y hy).mp ((cost_comparison G b d jfit hu).mpr he'))))

theorem VectorList.select (h : VectorList G b d) (a : Active G)
    (hs : ∀ i j, G i j = G j i) (hp : PositiveTail G) (hd : 0 < d) :
    Progressions G b d := by
  obtain ⟨S,hS,h⟩ := h
  refine CandidateList.select ⟨S,hS,?_⟩ hd
  filter_upwards [h,a.attains hs hp b hd] with x hx he
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz,hx z hz⟩

end Squares.One
