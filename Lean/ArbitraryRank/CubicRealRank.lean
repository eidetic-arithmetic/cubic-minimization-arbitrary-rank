import CubicRealBox

/-! Injectivity reduces to the ordinary kernel. For an integral
matrix of full column rank, saturation is tested by the absence
of a nonzero preimage of an integer vector in a bounded open cube. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
open Hyperreal ArchimedeanClass
variable {Γ ι κ : Type} [Fintype ι] [Fintype κ] {A : MapV ι κ}

theorem inj_iff (h : StdMap A) :
    Function.Injective A ↔ ∀ x, StdV x → A x = 0 → x = 0 := by
  refine ⟨fun hi x _ hx => hi (hx.trans (map_zero _).symm),fun hh => ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨v,hv⟩ := trackV x
  exact (hv.eq StdV.zero.track).mpr ((((h.onTrack hv).eq StdV.zero.track).mp hx).mono
    fun i he => hh _ (hv.std i) he)

def Tuple.injective {T : Space Γ → Entries ι κ} (t : Tuple T) :
    Check fun x => Function.Injective (lin (T x)) := by
  let q := Check.allV (fun x (v : Space ι) => lin (T x) v = 0 → v = 0)
    ((((t.lift ι).asMap Tuple.last).eq Tuple.zero).imp (Tuple.last.eq Tuple.zero))
  exact q.congr fun _ hx => (inj_iff (t.std hx).lin).symm

theorem close_int {a : ℝ*} (ha : Std a) : ∃ i : ℤ, |a-i| < 1 := by
  let n := ⌊stdPart a⌋
  have h₁ : (n : ℝ*) ≤ sh a := by
    change (n : ℝ*) ≤ coeRingHom (stdPart a)
    rw [← map_intCast coeRingHom n]
    exact coe_le_coe.mpr (Int.floor_le _)
  have h₂ : sh a < (n : ℝ*) + 1 := by
    change coeRingHom (stdPart a) < (n : ℝ*) + 1
    rw [← map_intCast coeRingHom n,← map_one coeRingHom,← map_add]
    exact coe_lt_coe.mpr (Int.lt_floor_add_one _)
  rw [show sh a = a from ha] at h₁ h₂
  exact ⟨n,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

omit [Fintype κ] in
theorem cube_bound {b : ℕ} (h : ∀ j, Box b (A (unitV j))) {x : Space ι}
    (hx : ∀ i, |x i| < 1) : Box (Fintype.card ι * b) (A x) := by
  intro i
  rw [Elim.expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _j : ι, (b:ℝ*)) ?_ ?_)
  · exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx j).le).trans (h j i)
  · simp

theorem prim_iff {b : ℕ} (h : ZMap A) (hi : Function.Injective A)
    (hc : ∀ j, Box b (A (unitV j))) :
    Primitive A ↔ ∀ x, StdV x → (∀ i, |x i| < 1) →
      (ZedV (A x) ∧ Box (Fintype.card ι * b) (A x)) → x = 0 := by
  refine ⟨fun hp _ _ hx hh => funext fun i => (hp hh.1 i).hint.small (hx i),?_⟩
  intro hp x hx
  obtain ⟨v,hv⟩ := trackV x
  obtain ⟨j,hj⟩ := (((h.rat.std.onTrack hv).eq hx.std.track).mp rfl).exists
  have hs : StdV x := hi hj ▸ hv.std j
  choose d hd using fun i => close_int (hs i)
  have hd' : ∀ i, |(x-zvec d) i| < 1 := hd
  have hz : ZedV (A (x-zvec d)) := by rw [map_sub];exact hx.sub (h (zvec_zed d))
  have he := hp _ (hs.sub (zvec_zed d).std) hd' ⟨hz,cube_bound hc hd'⟩
  rw [sub_eq_zero.mp he]
  exact zvec_zed _

def Check.primitive {b : ℕ} (h : ZMap A) (hi : Function.Injective A)
    (hc : ∀ j, Box b (A (unitV j))) : Check fun _ : Space Γ => Primitive A := by
  let t : Tuple (fun x : Space (Γ ⊕ ι) => x ∘ Sum.inr) := Tuple.last
  let q := allV (fun _ : Space Γ => fun y : Space ι => (∀ i, |y i| < 1) →
      (ZedV (A y) ∧ Box (Fintype.card ι * b) (A y)) → y = 0)
    ((each fun i => (t.get i).abs.lt Expr.one).imp
      (((t.map h.rat.alg).zbox _).imp (t.eq Tuple.zero)))
  exact q.congr fun _ _ => (prim_iff h hi hc).symm

#print axioms Check.primitive
end CubicMin.RCF
