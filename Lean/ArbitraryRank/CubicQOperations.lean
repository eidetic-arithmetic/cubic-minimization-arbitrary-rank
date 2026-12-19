import CubicQSemantics

/-! A constructor carries a quantifier-free real graph and an operation tag. At standard assignments the numerical compiler suffices. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Hyperreal
variable {A B C : Zone}

def Law (t : ℕ) := ∃ f : ℕ → ℕ, Computable f ∧ ∀ i w, value (f i) w = run t i w

theorem Gives.law {f : ℕ → Input → ℝ} {t} (h : Gives f)
    (he : ∀ i v, (↑(f i v) : ℝ*) = run t i (env v)) : Law t := by
  obtain ⟨g,hg,eg⟩ := h
  refine ⟨fun i => node t i (g i),?_,fun i w => ?_⟩
  · exact Computable.succ.comp (Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp hg) (Primrec₂.natPair.to_comp.comp (Computable.const t) Computable.id))
  by_cases hw : standard w
  · rw [← env_flatten hw,value_env,real_node,eg,he]
  exact value_nonstandard hw _ _ _

theorem Law.pair {t} (h : Law t) :
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ a b w, value (f a b) w = run t (Nat.pair a b) w := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun a b => f (Nat.pair a b),
    (hf.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)).to₂,
    fun a b => he (Nat.pair a b)⟩

theorem flag_bit (P : Prop) : (↑(RealQE.flag P) : ℝ*) = bit P := by
  by_cases hp : P <;> simp [RealQE.flag,bit,hp]

theorem lit : Law 0 := Gives.literal.law (fun _ _ => rfl)
theorem nat : Law 1 := Gives.nat.law (fun i _ => map_natCast coeRingHom i)
theorem var : Law 2 := Gives.variable.law (fun _ _ => rfl)
theorem up : Law 3 := Gives.up.law (fun _ _ => by rw [run,operate,shift_env,value_env])

theorem add : Law 4 := (Gives.binary (·+·) Expr.add).law fun i v => by
  rw [run,operate,value_env,value_env,coe_add]

theorem sub : Law 5 := (Gives.binary (·-·) Expr.sub).law fun i v => by
  rw [run,operate,value_env,value_env,coe_sub]

theorem mul : Law 6 := (Gives.binary (·*·) Expr.mul).law fun i v => by
  rw [run,operate,value_env,value_env,coe_mul]

theorem inv : Law 7 := (Gives.unary Inv.inv Expr.inv).law fun i v => by
  rw [run,operate,value_env,coe_inv]

theorem pos : Law 8 := (Gives.unary (fun x => RealQE.flag (0 < x)) Expr.pos).law fun i v => by
  rw [run,operate,value_env,flag_bit,coe_pos]

theorem bind : Law 9 := Gives.bind.law fun i v => by
  rw [run,operate,flag_bit] <;> try decide
  apply congrArg bit
  apply propext
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := row_all hy
    rw [insert_env,value_env,h x,coe_one]
  intro h x
  have hv := h _ (row_std _ x)
  rw [insert_env,value_env,← coe_one,coe_eq_coe] at hv
  exact hv

#print axioms Gives.law
#print axioms Law.pair
#print axioms bind
end CubicMin.Machine.QE
