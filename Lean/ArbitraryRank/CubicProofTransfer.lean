import CubicProofRoute

/-! Soundness of a proposed cancellation reduction. The child space need only contain all homogeneous differences and their images. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



variable {D : Dialect} {P : Book} {m v w c : ℕ} {M : Op (Fin m)}
  {s : PowerSystem (Fin m)} {l : Form (Fin m)} {a : ℝ*} {x : Space (Fin m)}

theorem Routes.reject {F : Space (Fin m) → Prop} (h : Routes D P w F)
    (hs : Sound D M P) (hm : LogEntries M) (hz : ZedV x) (hx : x ∈ plane m w)
    (hy : M x ∈ plane m w) (hf : F (exponentiate (M x))) : False :=
  hs.reject hz hx (h _ (hm.std hz.std).exponentiate ⟨_,hy,hm.std hz.std,rfl⟩ hf)

theorem Drop.reject (h : Drop D M P v c s l a) (hs : Sound D M P)
    (hm : LogEntries M) (hl : IntL l) (ha : Alg a) (hp : 0 < a)
    (hz : ZedV x) (hv : x ∈ plane m v) (he : exponential (l (M x)) = a)
    (hx : s.Pass (M x)) : False := by
  obtain ⟨hc,w,_,hk,ht⟩ := h
  obtain ⟨r,hr,hb,hu,hr'⟩ := hc.one hm hl ha hp hz hv he
  let W := plane m w
  have hi : l (M (x-r)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact exponential_strict.injective (he.trans hr'.symm)
  have hw : x-r ∈ W ⊓ W.comap M := hc.all hm hl ha hp (W ⊓ W.comap M)
    (fun y hy hy' hv' he' => hk y hy hy' hv' he') (hz.sub hr) ((plane m v).sub_mem hv hu) hi
  refine (ht r hr hb hu hr').reject hs hm (hz.sub hr) hw.1 hw.2 ?_
  rw [← exp_mul,← map_add,add_sub_cancel]
  exact (s.polynomial_exp _).mpr hx

#print axioms Routes.reject
#print axioms Drop.reject
end CubicMin.Machine.Powers
