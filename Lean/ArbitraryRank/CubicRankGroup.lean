import CubicRankWitness

/-! Reuse the rationally verified approximation constant in place of a chosen real covering radius. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers
open Hyperreal ArchimedeanClass
variable {m : ℕ} {M : Fin m → Fin m → ℝ} {L : ℕ} {Z : Fin m → Fin m → ℤ}

theorem Rank.cover (h : Rank (expTable M) L Z)
    {r : Space (Fin m)} (hr : StdV r) (hp : ∀ i, 0 < r i) :
    ∃ z : Fin m → ℤ, Cover.Approx L r (expV (logMap M (fun i => ↑(z i)))) := by
  have hC := ((rank_iff (show 1 < L by exact_mod_cast h.1)).mp h).1
  let s := fun k => stdPart (r k)
  have he (k) : (s k : ℝ*) = r k := hr k
  have hs (k) : 0 < s k := coe_pos.mp ((he k).symm ▸ hp k : 0 < (s k : ℝ*))
  obtain ⟨x,hx⟩ := h.onto (fun k => -Real.log (s k))
  refine ⟨fun i => ⌊x i⌋,fun k => ?_⟩
  have hd := abs_le.mp (round_error M x k)
  rw [hx,sub_neg_eq_add,add_comm] at hd
  have hu := (Real.exp_le_exp.mpr hd.2).trans hC
  have hl := Real.exp_le_exp.mpr hd.1
  rw [Real.exp_neg] at hl
  have hv := (inv_le_iff_one_le_mul₀' (Real.exp_pos (logBound M))).mp hl
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  rw [Real.exp_add,Real.exp_log (hs k)] at hu hv'
  rw [mul_comm] at hv'
  have hc : ((L : ℝ) : ℝ*) = (L : ℝ*) := map_natCast coeRingHom L
  rw [← he k,expV,← coe_mul,← hc,← coe_mul,← coe_one,coe_le_coe,coe_le_coe]
  exact ⟨hu,hv'⟩

variable {ι : Type} {f : Marked ι} {c : Cover f (Fin m)} (a : c.UnitBasis)

def group (h : Rank (expTable a.M) L Z) : c.Group where
  gen := a.gen
  ok := a.ok
  C := L
  cover := by
    intro r hr hp
    obtain ⟨z,hz⟩ := h.cover hr hp
    obtain ⟨g,u,hg,hu,hi,ha⟩ := a.word z
    exact ⟨g,u,_,hg,hu,hi,expV_std _,ha,hz⟩

def HasBasis (X : Fin m → Fin m → ℝ*) (L : ℕ) (Z : Fin m → Fin m → ℤ)
    (c : Cover f (Fin m)) (p n : Fin m → Op ι) : Prop :=
  Rank X L Z ∧ (∀ i k, 0 < X i k) ∧ ∀ i,
    ZMap (p i) ∧ ZMap (n i) ∧
    c.Action (p i) (fun k => X k i) ∧ c.Action (n i) (fun k => (X k i)⁻¹) ∧
    (n i).comp (p i) = LinearMap.id ∧ (p i).comp (n i) = LinearMap.id

theorem basis (h : Rank (expTable a.M) L Z) :
    HasBasis (expTable a.M) L Z c a.pos a.neg := by
  refine ⟨h,a.pos_base,fun i => ⟨(a.pairs i).pos.lattice,(a.pairs i).neg.lattice,
    (a.pairs i).pos.action,?_,LinearMap.ext (a.pairs i).left,LinearMap.ext (a.pairs i).right⟩⟩
  have he : (fun k => (expTable a.M k i)⁻¹) = expV (-(fun k => a.M k i)) := by
    funext k
    simp [expTable,expV,Real.exp_neg]
  rw [he]
  exact (a.pairs i).neg.action

theorem HasBasis.realize {X : Fin m → Fin m → ℝ*} {p n : Fin m → Op ι}
    (h : HasBasis X L Z c p n) (hx : ∀ i k, Alg (X i k)) :
    ∃ a : c.UnitBasis, a.pos = p ∧ a.neg = n ∧ a.bases = X := by
  let M := fun i j => Real.log (stdPart (X i j))
  have he : expTable M = X := by
    funext i j
    have hh : (↑(stdPart (X i j)):ℝ*) = X i j := (hx i j).std
    have hp : 0 < stdPart (X i j) :=
      coe_pos.mp ((hh.symm ▸ h.2.1 i j) : 0 < (↑(stdPart (X i j)):ℝ*))
    rw [expTable,Real.exp_log hp]
    exact hh
  have hh : Rank (expTable M) L Z := he.symm ▸ h.1
  have ht : ∀ i, c.Pair (fun k => M k i) (p i) (n i) := by
    intro i
    obtain ⟨hp,hn,ha,hb,hl,hr⟩ := h.2.2 i
    have e : expV (fun k => M k i) = fun k => X k i :=
      funext fun k => congrFun (congrFun he k) i
    have e' : expV (-(fun k => M k i)) = fun k => (X k i)⁻¹ := by
      funext k
      change (↑(Real.exp (-M k i)):ℝ*) = _
      rw [Real.exp_neg,coe_inv]
      exact congrArg Inv.inv (congrFun e k)
    exact ⟨⟨hp,e.symm ▸ (show AlgV (fun k => X k i) from fun _ => hx _ _),e.symm ▸ ha⟩,
      ⟨hn,e'.symm ▸ (show AlgV (fun k => (X k i)⁻¹) from fun _ => (hx _ _).inv),e'.symm ▸ hb⟩,
      DFunLike.congr_fun hl,DFunLike.congr_fun hr⟩
  exact ⟨⟨M,hh.onto,p,n,ht⟩,rfl,rfl,he⟩

end Powers

#print axioms Powers.group
#print axioms Powers.HasBasis.realize
end CubicMin.Machine
