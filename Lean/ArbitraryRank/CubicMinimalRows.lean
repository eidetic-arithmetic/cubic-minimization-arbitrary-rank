import CubicFrameReduction

/-! Among decompositions of a dual row with small individual
contributions choose one with the fewest terms. The rows are
independent. Moreover, every rational kernel vector of their sum
lies in the kernel of each row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
variable {ι τ : Type} [Fintype ι] [Fintype τ] {x : Space ι} {y : Form ι}
  {l : τ → Form ι} {a : Space τ}

structure Reading (x : Space ι) (y : Form ι) (l : τ → Form ι) (a : Space τ) : Prop where
  alg : ∀ i, AlgL (l i)
  small : ∀ i, Small (gauge x) (a i * l i x)
  eq : (∑ i, a i • l i) = y

structure Reduced (x : Space ι) (y : Form ι) (l : τ → Form ι) (a : Space τ) : Prop
    extends Reading x y l a where
  rigid : ∀ {k : τ → Form ι} {b : Space τ}, Reading x y k b → ∀ j, b j • k j ≠ 0

theorem reduce (h : Reading x y l a) :
    ∃ (κ : Type) (_ : Fintype κ) (k : κ → Form ι) (b : Space κ), Reduced x y k b := by
  classical
  let p := fun n => ∃ (κ : Type) (_ : Fintype κ) (k : κ → Form ι) (b : Space κ),
    Fintype.card κ = n ∧ Reading x y k b
  have ex : ∃ n, p n := ⟨_,τ,_,l,a,rfl,h⟩
  obtain ⟨κ,hκ,k,b,he,hh⟩ := Nat.find_spec ex
  refine ⟨κ,hκ,k,b,hh,?_⟩
  intro L A hr j hj
  let s := Finset.univ.erase j
  have hs : Fintype.card s < Nat.find ex := by
    rw [Fintype.card_coe,← he,← Finset.card_univ]
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ j)
  apply Nat.find_min ex hs
  refine ⟨s,inferInstance,fun i => L i,fun i => A i,rfl,fun i => hr.alg i,fun i => hr.small i,?_⟩
  have hv := Finset.sum_erase_add Finset.univ (fun i => A i • L i) (Finset.mem_univ j)
  rw [hj,add_zero,hr.eq] at hv
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => A i • L i)).symm.trans hv

namespace Reduced

theorem independent (h : Reduced x y l a) : LinearIndependent ℝ* l := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => |c k * l k x|)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have hn' := (Finset.mem_filter.mp hj).2
  let b := fun k => a k - a j / c j * c k
  have hr : Reading x y l b := by
    refine ⟨h.alg,fun k => ?_,?_⟩
    · unfold b
      rw [sub_mul]
      apply (h.small k).sub
      by_cases hk : c k = 0
      · rw [hk,mul_zero,zero_mul]
        exact Small.zero
      apply (h.small j).of_abs_le
      rw [mul_assoc,abs_mul]
      apply (mul_le_mul_of_nonneg_left (hmax k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hk⟩)) (abs_nonneg _)).trans
      rw [← abs_mul,← mul_assoc,div_mul_cancel₀ _ hn']
    · have hv : ∑ k, b k • l k = (∑ k, a k • l k) - (a j / c j) • (∑ k, c k • l k) := by
        rw [Finset.smul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => LinearMap.ext fun z => ?_
        simp only [b,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        ring
      rw [hv,hc,smul_zero,sub_zero,h.eq]
  apply h.rigid hr j
  simp [b,div_mul_cancel₀ _ hn']

theorem kernel (h : Reduced x y l a) (hd : Huge (gauge x)) {v : Space ι} (hv : RatV v)
    (hy : y v = 0) (i) : l i v = 0 := by
  classical
  by_contra hn
  let s := Finset.univ.filter (fun j => l j v ≠ 0)
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun k => |l k x|)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have hn' := (Finset.mem_filter.mp hj).2
  let c := fun k => l k v / l j v
  have hc (k) : Alg (c k) := (h.alg k hv.alg).div (h.alg j hv.alg)
  let L := fun k => l k - c k • l j
  have hr : Reading x y L a := by
    refine ⟨fun k _ hw => (h.alg k hw).sub ((hc k).mul (h.alg j hw)),fun k => ?_,?_⟩
    · unfold L
      rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_sub]
      apply (h.small k).sub
      by_cases hk : l k v = 0
      · unfold c
        rw [hk,zero_div,zero_mul,mul_zero]
        exact Small.zero
      rw [mul_left_comm]
      apply (hd.slow (hc k).std.lim).mul_small
      apply (h.small k).of_abs_le
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hmin k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hk⟩)) (abs_nonneg _)
    · have hh : ∑ k, a k * c k = 0 := by
        rw [← h.eq,LinearMap.sum_apply] at hy
        simp only [LinearMap.smul_apply,smul_eq_mul] at hy
        simp only [c,← mul_div_assoc,← Finset.sum_div,hy,zero_div]
      simp only [L,smul_sub,← mul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,hh,zero_smul,
        sub_zero,h.eq]
  apply h.rigid hr j
  simp [L,c,div_self hn']

end Reduced
#print axioms Reduced.independent
#print axioms Reduced.kernel
end CubicMin.Pivot
