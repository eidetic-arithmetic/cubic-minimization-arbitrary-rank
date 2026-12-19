import CubicRelSplit

/-! An explicit finite test for homogeneous containment and solvability at exponent one, including an arbitrary number of rows. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Relation
open scoped Classical
open Galois



variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : κ → ι → ℝ*} {z : ι → ℤ}
  {D d b : ℕ} {f : ℕ → ℤ}

structure Bound (x : κ → ι → ℝ*) (b : ℕ) : Prop where
  positive : ∀ j i, 0 < x j i
  alg : ∀ j i, Alg (x j i)
  cert : ∃ D d : ℕ, 0 < D ∧ ∃ f : ℕ → ℤ, (∀ j i, Equation D d f (x j i)) ∧
    limit D d (Fintype.card ι) (Fintype.card κ) f ≤ b

theorem expand (h : Bound x b) (i : ι) (P : (ι → ℤ) → Prop)
    (small : ∀ u, Kernel x u → Inside b u → 0 ≤ u i → u i ≤ 1 → P u)
    (add : ∀ u v, 0 ≤ u i → 0 ≤ v i → u i + v i ≤ 1 → P u → P v → P (u+v))
    (hz : Kernel x z) (h0 : 0 ≤ z i) (h1 : z i ≤ 1) : P z := by
  obtain ⟨D,d,hD,f,hf,hb⟩ := h.cert
  have hh : Inside (Finset.univ.sup fun j => (z j).natAbs) z := by
    intro j
    have ht := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ j)
    rw [← Int.natCast_natAbs]
    exact_mod_cast ht
  generalize hR : (Finset.univ.sup fun j => (z j).natAbs) = R at hh
  clear hR
  induction R using Nat.strong_induction_on generalizing z with
  | ind R ih =>
    by_cases hr : R ≤ b
    · exact small z hz (fun j => (hh j).trans (by exact_mod_cast hr)) h0 h1
    obtain ⟨s,hs,t,ht,u,v,rfl,hu,hv,hsu,htv,he⟩ :=
      Relation.split hD h.positive h.alg hf (hb.trans_lt (lt_of_not_ge hr)) hz hh
    obtain ⟨hu0,hv0⟩ := he i h0
    rw [Pi.add_apply] at h1
    exact add u v hu0 hv0 h1 (ih s hs hu hu0 (by omega) hsu) (ih t ht hv hv0 (by omega) htv)

theorem Bound.homogeneous (h : Bound x b) (i : ι) (P : (ι → ℤ) → Prop)
    (small : ∀ u, Kernel x u → Inside b u → u i = 0 → P u)
    (add : ∀ u v, P u → P v → P (u+v)) (hz : Kernel x z) (hi : z i = 0) : P z := by
  refine expand h i (fun u => u i = 0 → P u) (fun u hu hb _ _ => small u hu hb)
    ?_ hz hi.ge (by omega) hi
  intro u v hu hv _ ha hb hc
  rw [Pi.add_apply] at hc
  exact add _ _ (ha (by omega)) (hb (by omega))

theorem Bound.affine (h : Bound x b) (i : ι) (hz : Kernel x z) (hi : z i = 1) :
    ∃ r, Kernel x r ∧ Inside b r ∧ r i = 1 := by
  refine expand h i (fun u => u i = 1 → ∃ r, Kernel x r ∧ Inside b r ∧ r i = 1)
    (fun u hu hb _ _ hr => ⟨u,hu,hb,hr⟩) ?_ hz (by omega) hi.le hi
  intro u v hu hv _ ha hb hc
  rw [Pi.add_apply] at hc
  rcases (show u i = 1 ∨ v i = 1 by omega) with he|he
  · exact ha he
  exact hb he

#print axioms expand
#print axioms Bound.homogeneous
#print axioms Bound.affine
end CubicMin.Machine.Relation
