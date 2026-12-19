import CubicQOperations
import CubicNumbers

/-! Construct the ordered-field interface used in the integer optimizer, including every semantic equation, without an arithmetic assumption. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Hyperreal ArchimedeanClass
variable {A B C : Zone}

theorem numeral (i) : Alg (↑(number i) : ℝ*) :=
  alg_iff.mpr ⟨Std.real _,(number_alg i).algHom Galois.realH⟩

theorem enumerate (x) (h : Alg x) : ∃ i, (↑(number i) : ℝ*) = x := by
  have he : Galois.realH (stdPart x) = x := h.std
  obtain ⟨i,hi⟩ := number_all (Galois.pull_alg Galois.realH (he.symm ▸ h.algebraic))
  exact ⟨i,by rw [hi];exact he⟩

theorem dialect : ∃ D : Dialect, D.coeff = fun i => (↑(number i) : ℝ*) := by
  obtain ⟨l,hl,el⟩ := lit
  obtain ⟨a,ha,ea⟩ := nat
  obtain ⟨v,hv,ev⟩ := var
  obtain ⟨u,hu,eu⟩ := up
  obtain ⟨s,hs,es⟩ := Law.pair add
  obtain ⟨d,hd,ed⟩ := Law.pair sub
  obtain ⟨m,hm,em⟩ := Law.pair mul
  obtain ⟨r,hr,er⟩ := inv
  obtain ⟨p,hp,ep⟩ := pos
  obtain ⟨b,hb,eb⟩ := Law.pair bind
  obtain ⟨t,ht,et⟩ := testZero
  refine ⟨⟨fun i => ↑(number i),numeral,enumerate,value,l,a,v,u,s,d,m,r,p,b,t,
    hl,ha,hv,hu,hs,hd,hm,hr,hp,hb,ht,el,ea,ev,?_,?_,?_,?_,er,ep,?_,?_⟩,rfl⟩
  · intro i n y w
    rw [eu,run,operate]
    rfl
  · intro i j w
    rw [es,run,operate,Nat.unpair_pair]
  · intro i j w
    rw [ed,run,operate,Nat.unpair_pair]
  · intro i j w
    rw [em,run,operate,Nat.unpair_pair]
  · intro n i w
    simp only [eb,run,operate,Nat.unpair_pair]
    rw [Nat.unpair_pair]
  · intro i
    rw [et,← env_zero,value_env,← coe_one,coe_eq_coe]

noncomputable def canonical : Dialect := dialect.choose

theorem canonical_number (i) : canonical.coeff i = (↑(number i) : ℝ*) :=
  congrFun dialect.choose_spec i

#print axioms numeral
#print axioms enumerate
#print axioms dialect
#print axioms canonical_number
end CubicMin.Machine.QE
