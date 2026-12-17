import CubicScalarResidual
namespace CubicContactRowGap
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicCompactInequality CubicShiftedJets
open CubicCriticalQuartic CubicPenaltyLimit CubicMomentRows CubicQuarticPenalty CubicPinnedQuartics
open CubicEssentialContact CubicGeometricJets Metric

def terms (b : Point 4) : Terms 4 := List.ofFn (fun i => (b i,axis i 1))
def val (b : Point 4) (d : V 4) : ℝ := ∑ i,(b i:ℝ)*d i

theorem row_eval (b : Point 4) (d : V 4) : eval (terms b) d=val b d := by
  simp [terms,val,eval,List.map_ofFn,List.sum_ofFn,Function.comp_def,power_axis,Fin.sum_univ_four]; ring

theorem magnitude (b : Point 4) (T : ℕ) (h : ∀ i,|b i|≤(2:ℤ)^T) :
    weight (terms b)≤(2:ℤ)^(T+2) := by
  simp only [terms,weight,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq (by simp [pow_add]; ring)

theorem degree_row (b : Point 4) : ∀ s∈terms b,degree s.2≤3 := by
  intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs; simp [degree_axis]

def bits (S T : ℕ) := denBits (2*S+T+10)

theorem cap_bits (b : Point 4) (g : Input 4) (j : Fin 4) (S T : ℕ)
    (m : CubicPolarChart.mass g≤(2:ℤ)^S) (h : ∀ i,|b i|≤(2:ℤ)^T) :
    gapCap (terms b) (test g j)+1≤(2:ℤ)^bits S T := by
  let U := 2*S+T+10
  have bnd := (magnitude b T h).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show T+2≤U by dsimp [U]; omega))
  have qnd := (mass_bound g j S m).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 2*S+8≤U by dsimp [U]; omega))
  have p : 0≤2+6*weight (terms b)+8*weight (test g j) := by have := weight_nonneg (terms b); have := weight_nonneg (test g j); omega
  have up : 2+6*weight (terms b)+8*weight (test g j)≤(2:ℤ)^(U+4) := by
    rw [pow_add]; norm_num; have := one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=U); omega
  have z := CubicRealSublevel.determinant_bits (I 4) _ _ p up
  let D := Fintype.card (I 4)
  have count : Fintype.card (Id 4)≤(CubicMomentRows.bound 4+1)^4 := by apply (Fintype.card_subtype_le _).trans; simp
  have index : D≤2*20^4 := by simp only [D,I,Fintype.card_sum,two_mul]; norm_num [CubicMomentRows.bound] at count ⊢; omega
  change gapCap (terms b) (test g j)+1≤(2:ℤ)^(D*(D+(U+4)+2)+1) at z
  exact z.trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2)
    (Nat.add_le_add_right (Nat.mul_le_mul index (by omega : D+(U+4)+2≤2*20^4+U+6)) 1))

theorem gap (g : Input 4) (S T : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (core : Core g S)
    (j : Fin 4) (d : V 4) (hd : d∈locus (test g j)) (b : Point 4) (h : ∀ i,|b i|≤(2:ℤ)^T)
    (nz : val b d≠0) : 1/(2:ℝ)^bits S T < |val b d| := by
  classical
  have cop := core.1.2.2.2.2.1
  have irr := (core.2.2.2.2.2 rfl).1
  have fin := CubicQuaternaryContactField.finite g j (fun u nn => (leading g u) ▸ cop u nn) irr
    (CubicShortConeDirection.no_singular_plane g S m core.1 irr)
  letI := fin.fintype
  obtain ⟨r,rp,eq⟩ := Metric.exists_closedBall_inter_eq_singleton_of_discrete hd
  have only (x : V 4) (hx : x∈locus (test g j)) (ball : x∈closedBall d r) : x=d := by
    exact Set.mem_singleton_iff.mp (eq ▸ (show x∈closedBall d r ∩ locus (test g j) from ⟨ball,hx⟩))
  have z := component_gap (terms b) (test g j) (degree_row b) (degree_bound g j)
    (closedBall d r) isClosed_closedBall d ⟨hd.1,mem_closedBall_self rp.le⟩ hd.2
    (fun x hx => by rw [value_eq]; linarith only [cop x hx.1.1,sq_nonneg (value (part 2 g) x),sq_nonneg (value (inward g) x),sq_nonneg (x j-1)])
    (fun x hx ze => by rw [only x ⟨hx.1,ze⟩ hx.2]; exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ rp))
    (fun x hx ze => by rw [only x ⟨hx.1,ze⟩ hx.2]) (by rwa [row_eval])
  rw [row_eval] at z
  have cap_nn {n : ℕ} (p q : Terms n) : 0≤gapCap p q := by
    have hn : 0≤2+6*weight p+8*weight q := by have := weight_nonneg p; have := weight_nonneg q; omega
    unfold gapCap CubicPencilHeight.cap; exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (by positivity)) (pow_nonneg hn _)
  let C := gapCap (terms b) (test g j)
  have nn : 0≤C := cap_nn _ _
  have up : C+1≤(2:ℤ)^bits S T := cap_bits b g j S T m h
  have cp : (0:ℝ)<(C:ℝ)+1 := by exact_mod_cast (show (0:ℤ)<C+1 by omega)
  have bound : (C:ℝ)+1≤(2:ℝ)^bits S T := by exact_mod_cast up
  exact (one_div_le_one_div_of_le cp bound).trans_lt z
end CubicContactRowGap
