import Squares.Strip
import Squares.Reindex

/-!
Producing the scalar data for the strip test. The assertion after the
cutoff is for every initial point, not just for an infinite subsequence.
-/
noncomputable section
namespace Squares.One.Search
open Polynomial Filter Matrix

theorem floor_lines (p : ℤ[X]) {q : ℤ[X]} (hq : q ≠ 0) :
    ∃ D : ℤ, 0 < D ∧ ∀ᶠ a in atTop, ∃ f : ℤ[X], ∀ t ≥ 0,
      eval t f = ⌊fracEval p q (a+D*t)⌋ := by
  obtain ⟨F⟩ := floor_plan p hq
  obtain ⟨M,hM⟩ := eventually_atTop.mp F.valid
  refine ⟨F.d,F.pos,?_⟩
  filter_upwards [eventually_ge_atTop M] with a ha
  have e : F.d*⌊fracEval p q a⌋ = eval a (F.num (a%F.d)) := by
    rw [hM _ ha,FloorPlan.num,eval_sub,eval_C]
  obtain ⟨f,hf⟩ := clear_den 1 e
  refine ⟨f, fun t ht => ?_⟩
  have h := hf t
  rw [one_mul,FloorPlan.num,eval_sub,eval_C] at h
  apply mul_left_cancel₀ F.pos.ne'
  rw [h,hM _ (ha.trans (le_add_of_nonneg_right (mul_nonneg F.pos.le ht)))]
  simp

theorem floor_close (L : ℤ) {A : ℤ} (h : 0 < A) :
    |A*⌊(↑(-L) : ℚ)/A⌋+L| ≤ A := by
  have ha : (0:ℚ) < A := by exact_mod_cast h
  let t := (↑(-L):ℚ)/A
  have l := (le_div_iff₀ ha).mp (Int.floor_le t)
  have u := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one t)
  change |A*⌊t⌋+L| ≤ A
  have a : ⌊t⌋*A ≤ -L := by exact_mod_cast l
  have b : -L < (⌊t⌋+1)*A := by exact_mod_cast u
  rw [abs_le]
  constructor <;> linarith

variable {I : Type} [Fintype I] [DecidableEq I]

def matrixAt (H : Matrix I I ℤ[X]) (x : ℤ) := fun i j => eval x (H i j)

def Rule (G : Matrix I I ℤ[X]) (b : I → ℤ[X]) (a D : ℤ) :=
  ∃ (i : I) (B : ℤ) (A p : ℤ[X]) (u : I → ℤ[X]), 0 ≤ B ∧
    ((∀ t ≥ 0, eval (a+D*t) (b i) = 0 ∧ ∀ j, eval (a+D*t) (G i j) = 0) ∨
      ∀ t ≥ 0, Test (matrixAt G (a+D*t)) (evalVec (a+D*t) b) i
        (eval t p) B (eval t A) (evalVec t u))

theorem active_rule {G : Matrix I I ℤ[X]} (h : Active G) (hp : PositiveTail G)
    (b : I → ℤ[X]) (i : I) (hi : ∀ k, (G k k).natDegree ≤ (G i i).natDegree) :
    ∃ D : ℤ, 0 < D ∧ ∀ᶠ a in atTop, Rule G b a D := by
  let u := fun k => G.det * G.adjugate k i
  let A := G.det^2
  let L := plin b u
  let B := max 3 (radiusCap G i)
  have hb : 3 ≤ B := le_max_left _ _
  have hc : radiusCap G i ≤ B := le_max_right _ _
  have ha : A ≠ 0 := pow_ne_zero _ h.nonsingular
  obtain ⟨D,hD,hf⟩ := floor_lines (-L) ha
  have diag : ∀ᶠ x in atTop, ∀ j, 0 ≤ eval x (G j j) := by
    filter_upwards [hp.psd] with x hx j
    simpa [atQ] using hx.diagonal j
  have hv : ∀ᶠ x in atTop, 0 ≤ eval x (G.adjugate i i * G.det) := by
    have nn := hp.at_vector
    filter_upwards [nn] with x hx
    rw [← adj_value]
    have eq : ∀ v : I → ℤ[X], v ⬝ᵥ (G *ᵥ v) = pair G v v := by
      intro v
      simp only [dotProduct,mulVec,pair,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    exact hx _
  let good := diag.and (hv.and ((h.bound i hi).and
    ((eventually_ne h.nonsingular).and (eventually_ne (h.cofactor_ne i)))))
  obtain ⟨M,hM⟩ := eventually_atTop.mp good
  refine ⟨D,hD,?_⟩
  filter_upwards [hf,eventually_ge_atTop M] with a ha' ham
  obtain ⟨p,hp'⟩ := ha'
  let g := C a + C D*X
  refine ⟨i,B,A.comp g,p,fun k => (u k).comp g,by omega,Or.inr ?_⟩
  intro t ht
  let x := a+D*t
  have he (f : ℤ[X]) : eval t (f.comp g) = eval x f := by simp [g,x]
  obtain ⟨hd,hv,hw,hn,hco⟩ := hM x (ham.trans (le_add_of_nonneg_right (mul_nonneg hD.le ht)))
  have pos : 0 < eval x A := by rw [show A = G.det^2 from rfl,eval_pow]; exact sq_pos_of_ne_zero hn
  have hu : 0 < eval x (u i) := by
    rw [eval_mul] at hv
    simpa only [u,eval_mul,mul_comm] using hv.lt_of_ne (Ne.symm (mul_ne_zero hco hn))
  simp only [Test,matrixAt,evalVec,he]
  refine ⟨hd,?_,pos,hu,?_,hb,?_⟩
  · intro j
    have e : (∑ k, G j k * G.adjugate k i) = if j=i then G.det else 0 :=
      adj_column G i j
    have e' : (∑ k, G j k * u k) = if j=i then A else 0 := by
      simp only [A,u,mul_left_comm (G j _) G.det,← Finset.mul_sum,e,mul_ite,mul_zero,pow_two]
    simpa only [eval_finsetSum,eval_mul,apply_ite (eval x),eval_zero] using congrArg (eval x) e'
  · rw [hp' t ht,fracEval,eval_neg]
    have h0 := floor_close (eval x L) pos
    simpa only [L,plin,eval_finsetSum,eval_mul] using h0
  · have t1 := mul_le_mul_of_nonneg_right hw.le (abs_nonneg (eval x G.det))
    have t2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (eval x G.det))
    rw [mul_assoc,← sq,sq_abs,← abs_mul] at t1
    have t3 := (le_abs_self _).trans (t1.trans t2)
    simpa only [A,u,eval_pow,eval_mul,mul_assoc,mul_comm (eval x G.det)] using t3

end Squares.One.Search
