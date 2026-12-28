import Squares.Tall

/-!
Solving a symmetric equation on the whole space or just on a kernel.
All vectors and forms are rational. No positive spectral lower bound enters.
-/
noncomputable section
namespace Squares.One
open Polynomial Filter Set

abbrev Form (V : Type) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ
abbrev Price (V : Type) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] ℚ

namespace Form
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {H G : Form V} {u v : V} {l : Price V}

def Sym (H : Form V) : Prop := ∀ u v, H u v = H v u
def Nonneg (H : Form V) : Prop := ∀ v, 0 ≤ H v v

theorem Sym.add (h : Sym H) (g : Sym G) : Sym (H+G) := by
  intro x y
  simp only [LinearMap.add_apply,h x y,g x y]

theorem Sym.scale (h : Sym H) (a : ℚ) : Sym (a • H) := by
  intro x y
  simp only [LinearMap.smul_apply,h x y]

theorem Sym.null (h : Sym H) (hp : Nonneg H) (hu : H u u = 0) : H u = 0 := by
  ext v
  have test : ∀ n : ℤ, 0 ≤ (2*H u v)*(n : ℚ) + H v v := by
    intro n
    have low := hp (v + (n : ℚ) • u)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hu,h v u] at low
    linarith only [low]
  have := affine_nonneg test
  simp only [LinearMap.zero_apply]
  linarith

theorem of_lower {c : ℚ} (h : ∀ v, 0 ≤ H v v + 2*l v + c) :
    Nonneg H ∧ ∀ v, H v v = 0 → l v = 0 := by
  have test (v : V) (n : ℤ) :
      0 ≤ H v v * (n : ℚ)^2 + 2*l v*n + c := by
    have k := h ((n : ℚ) • v)
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at k
    linarith only [k]
  refine ⟨fun v => second_sign (Eventually.of_forall (test v)),fun v hv => ?_⟩
  have := affine_nonneg (b := 2*l v) (c := c) (fun n => by simpa [hv] using test v n)
  linarith

variable [FiniteDimensional ℚ V]

theorem Sym.solve (h : Sym H) (hk : ∀ v, H v = 0 → l v = 0) :
    ∃ u, H u = l := by
  have ha : l ∈ H.ker.dualAnnihilator := (Submodule.mem_dualAnnihilator l).mpr hk
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at ha
  obtain ⟨u,hu⟩ := ha
  refine ⟨u,?_⟩
  ext v
  rw [← hu,LinearMap.flip_apply,h v u]

/-- It suffices to vanish on the radical of the restriction to S. -/
theorem Sym.solve_on (h : Sym H) (S : Submodule ℚ V)
    (hk : ∀ v ∈ S, (∀ w ∈ S, H v w = 0) → l v = 0) :
    ∃ z ∈ S, ∀ v ∈ S, H z v = l v := by
  let B : Form S := H.compl₁₂ S.subtype S.subtype
  have hs : Sym B := fun u v => h u v
  have hz : ∀ v, B v = 0 → (l.comp S.subtype) v = 0 := by
    intro v hv
    apply hk v v.property
    intro w hw
    exact DFunLike.congr_fun hv (⟨w,hw⟩ : S)
  obtain ⟨z,hz⟩ := hs.solve hz
  exact ⟨z,z.property,fun v hv => DFunLike.congr_fun hz (⟨v,hv⟩ : S)⟩

theorem Sym.solve_pair (h : Sym H) (g : Sym G)
    (hk : ∀ v, H v = 0 → G v v = 0 → l v = 0) :
    ∃ z p, H z = 0 ∧ H p + G z = l := by
  obtain ⟨z,hz,hl⟩ := g.solve_on (l := l) H.ker
    (fun v hv he => hk v hv (he v hv))
  obtain ⟨p,hp⟩ := h.solve (l := l-G z) (fun v hv => by
    rw [LinearMap.sub_apply,hl v hv,sub_self])
  exact ⟨z,p,hz,by rw [hp,sub_add_cancel]⟩

end Form
end Squares.One
