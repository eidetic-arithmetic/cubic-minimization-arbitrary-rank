import CubicRealSublevel

namespace CubicZeroFaceGap
open CubicPolyhedra CubicIntegerJets CubicDeformedBox CubicMomentRows CubicIntegralChart
open CubicQuadraticConstraints CubicCompactInequality
variable {n : ℕ}

noncomputable def system (F G : Input n) (j : Fin n) := lifted F::constraints G j

theorem quadratic (F G : Input n) (j : Fin n) : Quadratics (system F G j) := by
  intro q h t ht
  rcases List.mem_cons.mp h with rfl|h
  · exact CubicCompactInequality.quadratic F j (thresholdRow F) List.mem_cons_self t (List.mem_cons_of_mem _ ht)
  · exact CubicCompactInequality.quadratic G j q h t ht

theorem image (F G : Input n) (j : Fin n) (x : V n) :
    (∃ u∈feasible (system F G j),project u=x) ↔ x∈box n ∧ x j=1 ∧ value F x=0 ∧ value G x≤0 := by
  have rewrite (u : V (dim n)) (h : u∈feasible (constraints G j)) : eval (lifted F) u=value F (project u) :=
    lifted_eval F u ((equation_spec G j u).mp h.2).1
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h : u∈feasible (constraints G j) := ⟨hu.1,fun p hp => hu.2 p (List.mem_cons_of_mem _ hp)⟩
    obtain ⟨box,one,le⟩ := (CubicCompactInequality.image G j _).mp ⟨u,h,rfl⟩
    exact ⟨box,one,(rewrite u h).symm.trans (hu.2 _ List.mem_cons_self),le⟩
  · rintro ⟨box,one,zero,low⟩
    obtain ⟨u,hu,rfl⟩ := (CubicCompactInequality.image G j x).mpr ⟨box,one,low⟩
    exact ⟨u,⟨hu.1,by intro p hp; rcases List.mem_cons.mp hp with rfl|h; exact (rewrite u hu).trans zero; exact hu.2 _ h⟩,rfl⟩

theorem mass_lift (F : Input n) : weight (lifted F)=CubicPolarChart.mass F := by
  simp [lifted,weight,CubicPolarChart.mass,List.map_map,Function.comp_def]

theorem positive (F G T : Input n) (j : Fin n) (x : V n) (M : ℤ)
    (mF : CubicPolarChart.mass F≤M) (mG : CubicPolarChart.mass G≤M) (mT : CubicPolarChart.mass T≤M)
    (good : ∀ u∈box n,u j=1 → value F u=0 → value G u≤0 → 0 < value T u)
    (H : x∈box n) (J : x j=1) (Z : value F x=0) (L : value G x≤0) :
    1/((cap n (3*M+1):ℝ)+1) < value T x := by
  obtain ⟨u,hu,eq⟩ := (image F G j x).mpr ⟨H,J,Z,L⟩
  let K := feasible (system F G j)
  let g := lifted T
  have repr (v : V (dim n)) (vK : v∈K) : eval g v=value T (project v) :=
    lifted_eval T v ((equation_spec G j v).mp (fun q h => vK.2 q (List.mem_cons_of_mem _ h))).1
  obtain ⟨a,ha,best⟩ := (compact (system F G j)).exists_isMinOn ⟨u,hu⟩ (continuous_eval g).continuousOn
  obtain ⟨box,one,zero,low⟩ := (image F G j (project a)).mp ⟨a,ha,rfl⟩
  have pa : 0 < eval g a := by rw [repr a ha]; exact good _ box one zero low
  have dg : ∀ t∈g,degree t.2≤3 := fun t ht => (CubicCompactInequality.quadratic T j _ List.mem_cons_self t (List.mem_cons_of_mem _ ht)).trans (by decide)
  have sep := gap g _ dg (quadratic F G j) a ha best pa.ne'
  rw [abs_of_pos pa] at sep
  have sep' := sep.trans_le (best hu)
  rw [repr u hu,eq] at sep'
  let A := CubicQuadraticConstraints.bound g (system F G j)
  have me : CubicQuadraticConstraints.mass (system F G j)=CubicPolarChart.mass F+(2*CubicPolarChart.mass G+3+2*(n:ℤ)^2) := by
    change weight (lifted F)+CubicQuadraticConstraints.mass (constraints G j)=_; rw [mass_lift,mass_eq]
  have nonM := (CubicPolarChart.mass_nonneg F).trans mF
  have non := (squares_mass (system F G j)).1
  have sz : CubicQuadraticConstraints.mass (system F G j)≤3*M+3+2*(n:ℤ)^2 := by rw [me]; omega
  have cmp : 2+6*weight g+8*(CubicQuadraticConstraints.mass (system F G j))^2≤8+8*(2*(3*M+1)+3+2*(n:ℤ)^2)^2 := by
    rw [show weight g=_ from mass_lift T]
    have sq := pow_le_pow_left₀ non sz 2
    nlinarith only [sq,mT,nonM,sq_nonneg M,sq_nonneg (n:ℤ),mul_nonneg nonM (sq_nonneg (n:ℤ))]
  have nn : 0≤2+6*weight g+8*(CubicQuadraticConstraints.mass (system F G j))^2 := by have := weight_nonneg g; positivity
  have ab : A≤cap n (3*M+1) := by
    unfold A CubicQuadraticConstraints.bound cap CubicPencilHeight.cap
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cmp _) (by positivity)
  have ap : 0≤A := by unfold A CubicQuadraticConstraints.bound CubicPencilHeight.cap; positivity
  exact (one_div_le_one_div_of_le (by exact_mod_cast (show (0:ℤ)<A+1 by omega))
    (add_le_add_right (by exact_mod_cast ab) 1)).trans_lt sep'

/-- One computable translation makes the next homogeneous coefficient positive
on all normalized leading zeros. The derivative is allowed to vanish wherever
the next coefficient is already strictly positive. -/
def shiftSize (n : ℕ) (M : ℤ) : ℕ := ((M+1)*(cap n (3*M+1)+1)).toNat

theorem shift_positive (F G T : Input n) (M : ℤ) (mF : CubicPolarChart.mass F≤M)
    (mG : CubicPolarChart.mass G≤M) (mT : CubicPolarChart.mass T≤M)
    (j : Fin n) (x : V n) (box : x∈CubicDeformedBox.box n) (one : x j=1) (zero : value F x=0)
    (nn : ∀ u∈CubicDeformedBox.box n,u j=1 → value F u=0 → 0≤value T u)
    (sing : ∀ u∈CubicDeformedBox.box n,u j=1 → value F u=0 → value T u=0 → 0 < value G u) :
    0 < value G x+(shiftSize n M:ℝ)*value T x := by
  have tp := nn x box one zero
  by_cases gp : 0 < value G x
  · exact add_pos_of_pos_of_nonneg gp (mul_nonneg (Nat.cast_nonneg _) tp)
  have g (u) (hu) (uj) (z) (l : value G u≤0) : 0 < value T u :=
    lt_of_le_of_ne (nn u hu uj z) (fun e => (not_lt_of_ge l) (sing u hu uj z e.symm))
  have h := positive F G T j x M mF mG mT g box one zero (le_of_not_gt gp)
  let J := cap n (3*M+1)
  have jp : 0 < (J:ℝ)+1 := CubicRealSublevel.cap_pos .. 
  have M0 := (CubicPolarChart.mass_nonneg F).trans mF
  have J0 : 0≤J := by dsimp [J,cap,CubicPencilHeight.cap]; positivity
  have natural : (shiftSize n M:ℤ)=(M+1)*(J+1) := Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))
  have real : (shiftSize n M:ℝ)=((M:ℝ)+1)*((J:ℝ)+1) := by exact_mod_cast natural
  have h' := (div_lt_iff₀ jp).mp h
  have gd : -(M:ℝ)≤value G x := (abs_le.mp (value_bound G x box)).1.trans' (by exact_mod_cast neg_le_neg mG)
  rw [real]
  have m : (0:ℝ)≤M := by exact_mod_cast M0
  nlinarith only [gd,m,mul_lt_mul_of_pos_left h' (by linarith : (0:ℝ)<M+1)]


def shiftBits (S : ℕ) := S+1+CubicRealSublevel.bitWidth (S+2)

theorem shift_bits (n : ℕ) (k : n≤4) (M : ℤ) (m : 0≤M) (S : ℕ) (mass : M≤(2:ℤ)^S) :
    shiftSize (n+1) M≤2^shiftBits S := by
  have one : 1≤(2:ℤ)^S := one_le_pow₀ (by decide)
  have b : 3*M+1≤(2:ℤ)^(S+2) := by rw [pow_add]; norm_num; omega
  have capB := CubicRealSublevel.cap_bits n k (3*M+1) (by omega) _ b
  have l : M+1≤(2:ℤ)^(S+1) := by rw [pow_succ]; omega
  have p : 0≤cap (n+1) (3*M+1)+1 := by exact_mod_cast (CubicRealSublevel.cap_pos (n+1) (3*M+1)).le
  have h := mul_le_mul l capB p (by positivity)
  rw [←pow_add] at h
  have cast : (shiftSize (n+1) M:ℤ)=(M+1)*(cap (n+1) (3*M+1)+1) := Int.toNat_of_nonneg (mul_nonneg (by omega) p)
  rw [←cast] at h; exact_mod_cast h

end CubicZeroFaceGap
