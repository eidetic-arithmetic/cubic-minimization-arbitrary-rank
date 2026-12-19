import CubicRealBox

/-! An elementary transference argument. Projecting along a shortest
lattice vector preserves discreteness, even for a redundant list of
coordinates. A lift can be reduced to within half a pivot length. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Pivot
open Hyperreal ArchimedeanClass
variable {ι : Type} {A : Set (Space ι)} {v x : Space ι} {j : ι}

def Fits (x : Space ι) (B : ℝ*) : Prop := ∀ i, |x i| ≤ B

structure Discrete (A : Set (Space ι)) : Prop where
  std : ∀ ⦃x⦄, x ∈ A → StdV x
  reduce : ∀ ⦃x v⦄, x ∈ A → v ∈ A → ∀ k, Zed k → x - k • v ∈ A
  finite : ∀ B, Std B → {x ∈ A | Fits x B}.Finite

structure Shortest (A : Set (Space ι)) (v : Space ι) (j : ι) : Prop where
  mem : v ∈ A
  ne : v j ≠ 0
  peak : Fits v |v j|
  least : ∀ ⦃x⦄, x ∈ A → x ≠ 0 → ∃ i, |v j| ≤ |x i|

theorem shortest [Fintype ι] (h : Discrete A) (ha : x ∈ A) (hx : x ≠ 0) :
    ∃ v j, Shortest A v j := by
  classical
  obtain ⟨t,ht⟩ : ∃ t, x t ≠ 0 := Function.ne_iff.mp hx
  let : Nonempty ι := ⟨t⟩
  let B := fun z : Space ι => Finset.univ.sup' Finset.univ_nonempty (fun i => |z i|)
  have hb (z : Space ι) : Fits z (B z) := fun i => Finset.le_sup' (fun i => |z i|) (Finset.mem_univ i)
  have he (z : Space ι) : ∃ i, B z = |z i| := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |z i|)
    exact ⟨i,hi⟩
  have hr : Std (B x) := by
    obtain ⟨i,hi⟩ := he x
    rw [hi]
    exact (h.std ha i).abs
  have hf := h.finite _ hr
  let S := hf.toFinset.filter (· ≠ 0)
  have hS (z) : z ∈ S ↔ (z ∈ A ∧ Fits z (B x)) ∧ z ≠ 0 := by simp [S]
  obtain ⟨v,hv,hm⟩ := S.exists_min_image B ⟨x,(hS x).mpr ⟨⟨ha,hb x⟩,hx⟩⟩
  have hl := hm _ ((hS x).mpr ⟨⟨ha,hb x⟩,hx⟩)
  obtain ⟨⟨ha',-⟩,hn⟩ := (hS v).mp hv
  obtain ⟨j,hj⟩ := he v
  refine ⟨v,j,ha',?_,hj ▸ hb v,?_⟩
  · intro he'
    apply hn
    funext i
    exact abs_eq_zero.mp (le_antisymm ((hb v i).trans (by rw [hj,he',abs_zero])) (abs_nonneg _))
  · intro y hy hy'
    obtain ⟨i,hi⟩ := he y
    refine ⟨i,?_⟩
    rw [← hj,← hi]
    rcases le_total (B x) (B y) with hh|hh
    · exact hl.trans hh
    exact hm y ((hS y).mpr ⟨⟨hy,fun i => (hb y i).trans hh⟩,hy'⟩)

def cut (v : Space ι) (j : ι) : Op ι :=
  LinearMap.id - ((v j)⁻¹ • coord j).smulRight v

theorem eval (x : Space ι) : cut v j x = x - (x j / v j) • v := by
  simp [cut,div_eq_mul_inv,mul_comm]

theorem Shortest.kill (p : Shortest A v j) : cut v j v = 0 := by
  rw [eval,div_self p.ne,one_smul,sub_self]

theorem Shortest.zero (p : Shortest A v j) (x) : cut v j x j = 0 := by
  rw [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ p.ne,sub_self]

theorem Shortest.bound (p : Shortest A v j) {B : ℝ*} (hx : Fits x B) :
    Fits (cut v j x) (2*B) := by
  intro i
  rw [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,two_mul]
  refine (abs_sub _ _).trans (add_le_add (hx i) ?_)
  rw [abs_mul,abs_div]
  exact (mul_le_mul_of_nonneg_left (p.peak i)
    (div_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (by rw [div_mul_cancel₀ _ (abs_ne_zero.mpr p.ne)];exact hx j)

theorem nearest {u : ℝ*} (hu : Std u) : ∃ k, Zed k ∧ |u-k| ≤ 1/2 := by
  let n := round (stdPart u)
  refine ⟨n,⟨n,rfl⟩,?_⟩
  have hh := coe_le_coe.mpr (abs_sub_round (stdPart u))
  simpa only [coe_abs,coe_sub,coe_div,coe_one,← show u = (↑(stdPart u) : ℝ*) from hu.symm,
    show (↑(↑(round (stdPart u)) : ℝ) : ℝ*) = n from map_intCast coeRingHom n,
    show (↑(2:ℝ) : ℝ*) = 2 from map_ofNat coeRingHom 2] using hh

theorem Shortest.lift (p : Shortest A v j) (h : Discrete A) (hx : x ∈ A)
    {B : ℝ*} (hb : Fits (cut v j x) B) :
    ∃ k, Zed k ∧ x - k • v ∈ A ∧ Fits (x - k • v) (B + |v j|/2) := by
  obtain ⟨k,hk,he⟩ := nearest ((h.std hx j).div (h.std p.mem j))
  refine ⟨k,hk,h.reduce hx p.mem k hk,fun i => ?_⟩
  have hi : (x - k • v) i = cut v j x i + (x j/v j-k)*v i := by
    rw [eval,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [hi]
  refine (abs_add_le _ _).trans (add_le_add (hb i) ?_)
  rw [abs_mul]
  exact (mul_le_mul he (p.peak i) (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem Shortest.discrete (p : Shortest A v j) (h : Discrete A) :
    Discrete (cut v j '' A) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [eval]
    exact (h.std hx).sub ((h.std p.mem).smul ((h.std hx j).div (h.std p.mem j)))
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ k hk
    exact ⟨_,h.reduce hx hy k hk,by rw [map_sub,map_smul]⟩
  · intro B hB
    refine ((h.finite _ (hB.add ((h.std p.mem j).abs.div (Std.ofNat 2)))).image
      (cut v j)).subset ?_
    rintro _ ⟨⟨x,hx,rfl⟩,hb⟩
    obtain ⟨k,-,ha,he⟩ := p.lift h hx hb
    exact ⟨_,⟨ha,he⟩,by rw [map_sub,map_smul,p.kill,smul_zero,sub_zero]⟩

#print axioms Shortest.discrete
end CubicMin.Pivot
