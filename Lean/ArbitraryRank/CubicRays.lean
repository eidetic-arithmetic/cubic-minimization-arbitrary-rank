import CubicFlatField
import CubicCone

/-! A polyhedral cone inside a differentially stable subspace. Each
nonzero face contains an algebraic ray. Subtracting its largest allowed
multiple removes a wall from the positive support. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ : Type} {x y v : Space ι} {L : MapV ι κ}

structure RayCone (ι κ : Type) where
  W : Submodule ℝ* (Space ι)
  L : MapV ι κ
  pointed : ∀ ⦃x⦄, x ∈ W → L x = 0 → x = 0
  stable : ∀ (δ : Delta) ⦃x⦄, x ∈ W → δ.vec x ∈ W
  comm : ∀ (δ : Delta) (x), L (δ.vec x) = δ.vec (L x)

namespace RayCone
variable {C : RayCone ι κ}

def In (C : RayCone ι κ) (x : Space ι) : Prop := x ∈ C.W ∧ ∀ i, 0 ≤ C.L x i

theorem In.positive (h : C.In x) (hn : x ≠ 0) : ∃ i, 0 < C.L x i := by
  by_contra! he
  exact hn <| C.pointed h.1 <| funext fun i => le_antisymm (he i) (h.2 i)

variable [Fintype κ]

theorem In.subtract (h : C.In x) (hv : v ∈ C.W) (hp : ∃ i, 0 < C.L v i)
    (hs : support (C.L v) ⊆ support (C.L x)) :
    ∃ a : ℝ*, 0 < a ∧ C.In (x - a • v) ∧ support (C.L (x - a • v)) ⊂ support (C.L x) := by
  obtain ⟨a,i,ha,hi,he,hb⟩ := subtract_positive h.2 hp
  have hy : C.L x i ≠ 0 := mem_support.mp (hs (mem_support.mpr hi.ne'))
  have ha' : 0 < a := ha.lt_of_ne fun e => hy (by rw [he,← e,zero_mul])
  have hh (j) : C.L (x - a • v) j = C.L x j - a * C.L v j := by
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hsub : support (C.L (x - a • v)) ⊆ support (C.L x) := by
    intro j hj
    by_contra hz
    have h0 := mt (@hs j) hz
    simp only [mem_support,not_not] at h0 hz hj
    exact hj (by rw [hh,hz,h0,mul_zero,sub_zero])
  refine ⟨a,ha',⟨C.W.sub_mem h.1 (C.W.smul_mem a hv),
    fun j => by rw [hh];exact sub_nonneg.mpr (hb j)⟩,?_⟩
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨i,mem_support.mpr hy,by simp [he]⟩

theorem In.ray (h : C.In x) (hn : x ≠ 0) :
    ∃ v : Space ι, C.In v ∧ v ≠ 0 ∧ AlgV v ∧ support (C.L v) ⊆ support (C.L x) := by
  classical
  obtain ⟨j,hj⟩ := h.positive hn
  let good (v : Space ι) := C.In v ∧ C.L v j = 1 ∧ support (C.L v) ⊆ support (C.L x)
  have hb : ∃ n : ℕ, ∃ v, good v ∧ (support (C.L v)).card = n := by
    let t := (C.L x j)⁻¹
    refine ⟨_, t • x, ⟨⟨C.W.smul_mem _ h.1,?_⟩,?_,?_⟩,rfl⟩
    · intro k
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hj.le) (h.2 k)
    · rw [map_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hj.ne']
    · intro k hk
      simp only [mem_support,map_smul,Pi.smul_apply,smul_eq_mul] at hk ⊢
      exact right_ne_zero_of_mul hk
  obtain ⟨v,⟨hv,he,hs⟩,hm⟩ := Nat.find_spec hb
  have hext (w) (hw : w ∈ C.W) (hz : C.L w j = 0)
      (hl : support (C.L w) ⊆ support (C.L v)) : ¬∃ i, 0 < C.L w i := by
    intro hp
    obtain ⟨a,-,ha,ht⟩ := hv.subtract hw hp hl
    have he' : C.L (v - a • w) j = 1 := by simp [he,hz]
    have hg : good (v - a • w) := ⟨ha,he',ht.1.trans hs⟩
    exact (not_lt_of_ge (Nat.find_min' hb ⟨_,hg,rfl⟩)) ((Finset.card_lt_card ht).trans_eq hm)
  refine ⟨v,hv,fun e => by simp [e] at he,Delta.algV ?_,hs⟩
  intro δ
  have hw := C.stable δ hv.1
  have hz : C.L (δ.vec v) j = 0 := by rw [C.comm];simp [Delta.vec,he,δ.one]
  have hl : support (C.L (δ.vec v)) ⊆ support (C.L v) := by
    intro k hk
    rw [mem_support,C.comm] at hk
    exact mem_support.mpr fun he => hk (by simp [Delta.vec,he])
  have hl' : support (C.L (-δ.vec v)) ⊆ support (C.L v) := by
    intro k hk
    exact hl (by simpa using hk)
  have h1 := hext _ hw hz hl
  have h2 := hext _ (C.W.neg_mem hw) (by simp [hz]) hl'
  apply C.pointed hw
  funext k
  exact le_antisymm (le_of_not_gt fun hk => h1 ⟨k,hk⟩)
    (le_of_not_gt fun hk => h2 ⟨k,by simpa using hk⟩)

theorem In.decompose {x : Space ι} (h : C.In x) : Conic (fun v => C.In v ∧ AlgV v) x := by
  by_cases hn : x = 0
  · rw [hn]; exact Conic.zero
  obtain ⟨v,hv,hv',ha,hs⟩ := h.ray hn
  obtain ⟨a,hp,hr,ht⟩ := h.subtract hv.1 (hv.positive hv') hs
  have hh := hr.decompose
  simpa only [add_sub_cancel] using hh.add_ray ⟨hv,ha⟩ hp
termination_by (support (C.L x)).card
decreasing_by exact Finset.card_lt_card ht

end RayCone
#print axioms RayCone.In.decompose
end CubicMin
