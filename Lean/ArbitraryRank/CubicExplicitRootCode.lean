import CubicExplicitNorthcott
import CubicRelProgram
import CubicProofUnits

/-! Bound the code of a polynomial as a list of signed coefficients. This makes a finite search possible even for unbounded input degree. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Explicit
open NumberField Module Height
open scoped Classical
open Machine Machine.Relation
open Fintype (card)


theorem pair_le {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : Nat.pair a c ≤ Nat.pair b d :=
  (show Nat.pair a c ≤ Nat.pair b c from (show StrictMono (fun x => Nat.pair x c) from
    fun _ _ => Nat.pair_lt_pair_left _).monotone h).trans
      ((show StrictMono (Nat.pair b) from fun _ _ => Nat.pair_lt_pair_right _).monotone k)

theorem array_le {n : ℕ} {x y : Fin n → ℕ} (h : ∀ i, x i ≤ y i) :
    arrayCode x ≤ arrayCode y := by
  induction n with
  | zero => simp [arrayCode]
  | succ n ih =>
    unfold arrayCode
    rw [List.ofFn_succ,List.ofFn_succ,Encodable.encode_list_cons,Encodable.encode_list_cons,
      Encodable.encode_nat,Encodable.encode_nat]
    exact Nat.succ_le_succ (pair_le (h 0)
      (ih (x := fun i => x i.succ) (y := fun i => y i.succ) fun i => h i.succ))

def codeLimit (d c : ℕ) := arrayCode (fun _ : Fin (d+1) => Nat.pair c c)

theorem encode_eq {c d : ℕ} {f : ℕ → ℤ} (hf : ∀ i, |f i| ≤ (c:ℤ)) :
    ∃ a ≤ codeLimit d c, ∀ i ∈ Finset.range (d+1), series a i = f i := by
  refine ⟨arrayCode (fun i : Fin (d+1) => signedCode (f i)),array_le ?_,?_⟩
  · intro i
    have hh := abs_le.mp (hf i)
    exact pair_le (by omega) (by omega)
  intro i hi
  let j : Fin (d+1) := ⟨i,Finset.mem_range.mp hi⟩
  change series _ j.val = f j.val
  simp [series]

def FullList (R : Dialect) (m b v : ℕ) := ∀ d ≤ m, ∀ a ≤ codeLimit d (coeffLimit m b),
  ∀ n : ℕ, n ≤ 3^b → ∀ y : Space (Fin 1), StdV y → Equation 1 d (series a) (y 0) →
    ∃ t, y 0 / (n:ℝ*) = Powers.values R v t

theorem FullList.has {E : IntermediateField ℚ Galois.K} [NumberField E]
    {R : Dialect} {m b v : ℕ} (h : FullList R m b v) (hm : finrank ℚ E ≤ m)
    {x : ℝ*} {z : E} (hx : Galois.Rel x z.val) (hz : logHeight₁ z ≤ b) :
    ∃ t, x = Powers.values R v t := by
  obtain ⟨n,hn,hn',d,hd,f,hf,he⟩ := short_poly hm hz
  obtain ⟨a,ha,he'⟩ := encode_eq (d := d) hf
  have hq : Equation n d f x := by
    apply (relate_equation hx).mpr
    have ht := congrArg (E.val.restrictScalars ℤ) he
    rw [← Polynomial.aeval_algHom_apply,map_mul,map_natCast,map_zero] at ht
    exact ht
  have hp : Equation 1 d (series a) (n*x) := by
    unfold Equation
    rw [Nat.cast_one,one_mul]
    exact hq.trans (Finset.sum_congr rfl (fun i hi => by rw [he' i hi]))
  have hy := ((Galois.Corresponds.nat n).mul hx).alg.std
  have ht := h d hd a ha n hn' (fun _ => n*x) (fun _ => hy) hp
  change ∃ t, (n:ℝ*)*x/n = Powers.values R v t at ht
  rwa [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℝ*) ≠ 0)] at ht

#print axioms FullList.has
end CubicMin.Explicit
