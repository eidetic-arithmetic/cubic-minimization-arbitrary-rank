import CubicProofForm

/-! All rational subspaces are represented by finite lists of integer equations. Their multiplicative images use the same lists. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {m v w : ℕ} {V W : Submodule ℝ* (Space (Fin m))}

def count (v : ℕ) := v.unpair.1
def atRow (v : ℕ) (i : Fin (count v)) := fieldAt v.unpair.2 i.val

def plane (m v : ℕ) : Submodule ℝ* (Space (Fin m)) :=
  LinearMap.ker (LinearMap.pi (fun i => linear m (atRow v i)))

theorem member {x : Space (Fin m)} :
    x ∈ plane m v ↔ ∀ i, linear m (atRow v i) x = 0 := by
  rw [plane,LinearMap.mem_ker]
  exact funext_iff

theorem rational (m v : ℕ) : RatSpace (plane m v) := by
  intro x hx φ
  refine member.mpr fun i => ?_
  rw [(linear_int _ _).rat.extract,(member.mp hx) i,map_zero,Rat.cast_zero]

theorem plane_zero (m : ℕ) : plane m 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ => member.mpr fun i => ?_
  have he : count 0 = 0 := by decide
  have := i.isLt
  omega

theorem plane_all (h : RatSpace V) : ∃ v, plane m v = V := by
  obtain ⟨ι,hι,l,hl,he⟩ := h.integral
  choose r hr using fun i => linear_all (hl i)
  let e := Fintype.equivFin ι
  let v := Nat.pair (Fintype.card ι) (arrayCode fun i => r (e.symm i))
  have hv : count v = Fintype.card ι := by simp [count,v]
  have hval (i : Fin (count v)) : linear m (atRow v i) = l (e.symm (Fin.cast hv i)) := by
    rw [← hr]
    unfold atRow
    rw [show v.unpair.2 = _ from congrArg Prod.snd (Nat.unpair_pair _ _)]
    exact congrArg (linear m) (fieldAt_array _ (Fin.cast hv i))
  refine ⟨v,Submodule.ext fun x => ?_⟩
  rw [member,he]
  simp only [hval]
  constructor
  · intro hh j
    obtain ⟨i,rfl⟩ := ((finCongr hv).trans e.symm).surjective j
    exact hh i
  · exact fun hh i => hh _

theorem standard_le (h : RatSpace V) :
    V ≤ W ↔ ∀ x, StdV x → x ∈ V → x ∈ W :=
  ⟨fun hl _ _ hx => hl hx,fun hs => h.induction fun x hx hr => hs x hr.std hx⟩

theorem on_grid (h : RatSpace V) (hw : ∀ x, ZedV x → x ∈ V → x ∈ W) : V ≤ W := by
  refine h.induction fun x hx hr => ?_
  obtain ⟨r,hr,-,hz⟩ := hr.clear
  have he := W.smul_mem r⁻¹ (hw _ hz (V.smul_mem r hx))
  rwa [inv_smul_smul₀ hr.ne'] at he

theorem part {x : Space (Fin m)} (hx : StdV x) :
    PositivePart (plane m v) x ↔ (∀ i, 0 < x i) ∧ ∀ i, mono m (atRow v i) x = 1 := by
  constructor
  · rintro ⟨y,hy,-,rfl⟩
    exact ⟨fun _ => exponential_pos _,fun i => by
      rw [mono_exp,member.mp hy,exponential_zero]⟩
  rintro ⟨hp,he⟩
  obtain ⟨y,hy,rfl⟩ := exists_log hx hp
  refine ⟨y,member.mpr fun i => exponential_strict.injective ?_,hy,rfl⟩
  rw [← mono_exp,he,exponential_zero]

#print axioms rational
#print axioms plane_all
#print axioms on_grid
#print axioms part
end CubicMin.Machine.Powers
