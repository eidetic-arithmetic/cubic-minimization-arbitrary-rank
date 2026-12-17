import CubicPuncturedKernel
import CubicEssentialContact
import CubicScalarDifference
namespace CubicShortScalarShear
open CubicPolyhedra CubicIntegerJets CubicSingularJoins CubicRadicalKernel CubicGeometricRadical
open CubicScalarNormFacet CubicScalarDifference CubicEssentialContact CubicShortKernel

theorem off_diagonal (g : Input 4) (k : Fin 4) (u : Point 4) (a : ℚ)
    (square : ∀ x : V4 ℝ,polar (objective g) castQ x (CubicCriticalTail.castPoint u)=3*(a:ℝ)*(u k:ℝ)*(x k)^2)
    (i j : Fin 4) (ne : (i,j)≠(k,k)) : pair (coeff g i j) u=0 := by
  have h := rows (objective g) (CubicCriticalTail.castPoint u) i j
  have e : (pair (coeff g i j) u:ℝ)=∑ t,(row (objective g) i j t:ℝ)*(CubicCriticalTail.castPoint u t) := by
    simp only [pair,Int.cast_sum,Int.cast_mul,CubicCriticalTail.castPoint]
    apply Finset.sum_congr rfl; intro t _; have q := congrArg (fun z : ℚ => (z:ℝ)) (CubicRadicalHeight.coefficients g i j t)
    simp only [Rat.cast_intCast] at q; rw [q]
  have zero : (pair (coeff g i j) u:ℝ)=0 := by
    rw [e,h,square,square,square]; by_cases hi : i=k <;> by_cases hj : j=k
    · exact (ne (Prod.ext hi hj)).elim
    all_goals simp only [CubicGeometricRadical.axis,TernarySlices.axisZ,Pi.add_apply]; split_ifs <;> first | contradiction | subst_vars; simp_all
  exact_mod_cast zero

theorem shear (g : Input 4) (S : ℕ) (m : CubicPolarChart.mass g≤(2:ℤ)^S) (full : Full g)
    (k : Fin 4) (v : V4 ℚ) (a : ℚ) (vk : v k≠0) (ap : 0<a)
    (shape : ∀ x : V4 ℝ,cubic (objective g) castQ x=cubic (objective g) castQ (foot k (liftR v) x)+(a:ℝ)*(x k)^3) :
    ∃ s : Point 4,0<s k ∧ (∀ i,|s i|≤(2:ℤ)^CubicRadicalHeight.rayBits S) ∧
      (∀ i,(s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ)) ∧ ∃ p,DifferenceData (objective g) k s a p := by
  classical
  obtain ⟨u,up,original⟩ := oriented_step k v vk
  let I := {p : Fin 4 × Fin 4 // p≠(k,k)}
  let rows (p : I) := coeff g p.val.1 p.val.2
  have fixed (x : Point 4) (h : ∀ p,pair (rows p) x=0) (q : pair (coeff g k k) x=0) : x=0 := by
    by_contra nz; apply full ⟨x,nz,(CubicRadicalHeight.matrix_eq g x).mp ?_⟩
    intro i j; by_cases eq : (i,j)=(k,k)
    · have l := congrArg Prod.fst eq; have r := congrArg Prod.snd eq; change i=k at l; change j=k at r; simpa only [l,r] using q
    · exact h ⟨_,eq⟩
  have base (p : I) : pair (rows p) u=0 := off_diagonal g k u a
    (split_polar (objective g) k v u a original shape) p.val.1 p.val.2 p.property
  obtain ⟨s,sk,sB,prop⟩ := CubicPuncturedKernel.short rows (coeff g k k) (S+9)
    (fun p => CubicRadicalHeight.entries g S m p.val.1 p.val.2) fixed k u up base
  have matching (i) : (s i:ℝ)=(v i:ℝ)/(v k:ℝ)*(s k:ℝ) := by
    have c : (s i:ℝ)*(u k:ℝ)=(u i:ℝ)*(s k:ℝ) := by exact_mod_cast prop i
    rw [original i] at c
    apply mul_right_cancel₀ (by exact_mod_cast up.ne' : (u k:ℝ)≠0)
    linear_combination c
  exact ⟨s,sk,sB,matching,at_step (objective g) k v a vk ap shape s sk matching⟩
end CubicShortScalarShear
