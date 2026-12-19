import CubicLinearShadow

/-! Matrix coordinates for the infinitesimal equations. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
open LinearMap

abbrev Entries (ι κ : Type) := Space (κ × ι)
variable {ι κ η : Type} [Fintype ι]

def mat (P : MapV ι κ) : Entries ι κ := fun ij => P (unitV ij.2) ij.1

def lin (X : Entries ι κ) : MapV ι κ :=
  ∑ j, (coord j).smulRight (fun i => X (i,j))

theorem lin_apply (X : Entries ι κ) (x : Space ι) (i : κ) :
    lin X x i = ∑ j, x j * X (i,j) := by
  simp only [lin,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,coord_apply,
    Pi.smul_apply,smul_eq_mul]

@[simp] theorem mat_lin (X : Entries ι κ) : mat (lin X) = X := by
  classical
  ext ⟨i,j⟩
  simp [mat,lin_apply,unitV,Pi.single_apply]

@[simp] theorem lin_mat (P : MapV ι κ) : lin (mat P) = P := by
  apply LinearMap.ext
  intro x
  funext i
  rw [lin_apply]
  exact (Elim.expand P i x).symm

def entries : MapV ι κ ≃ₗ[ℝ*] Entries ι κ where
  toFun := mat
  invFun := lin
  left_inv := lin_mat
  right_inv := mat_lin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lin_add (X Y : Entries ι κ) : lin (X + Y) = lin X + lin Y :=
  (entries (ι := ι) (κ := κ)).symm.map_add X Y
theorem lin_smul (X : Entries ι κ) (t : ℝ*) : lin (t • X) = t • lin X :=
  (entries (ι := ι) (κ := κ)).symm.map_smul t X

variable {P Q : MapV ι κ} {X Y : Entries ι κ}

theorem StdMap.mat (h : StdMap P) : StdV (CubicMin.mat P) :=
  fun ij => h (unitV_std ij.2) ij.1

theorem StdV.lin (h : StdV X) : StdMap (CubicMin.lin X) := by
  intro x hx i
  rw [lin_apply]
  exact Std.sum fun j _ => (hx j).mul (h _)

theorem std_of_mat (h : StdV (mat P)) : StdMap P := by
  simpa using h.lin

theorem near_lin (h : NearV X Y) {x y : Space ι} (hx : NearV x y) :
    NearV (lin X x) (lin Y y) := by
  intro i
  rw [lin_apply,lin_apply]
  exact Near.sum fun j _ => (hx j).mul (h _)

theorem near_mat (h : NearV (mat P) (mat Q)) {x y : Space ι} (hx : NearV x y) :
    NearV (P x) (Q y) := by simpa using near_lin h hx

theorem Retraction.lin (π : Retraction) (X : Entries ι κ) {x : Space ι} (hx : StdV x) :
    π.vec (CubicMin.lin X x) = CubicMin.lin (π.vec X) x := by
  funext i
  change π.val (CubicMin.lin X x i) = _
  rw [lin_apply,lin_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => π.hom (hx j) _

def Retraction.project (π : Retraction) (P : MapV ι κ) : MapV ι κ :=
  CubicMin.lin (π.vec (mat P))

theorem Retraction.project_real (π : Retraction) (P : MapV ι κ) :
    StdMap (π.project P) := (π.std _).lin

theorem Retraction.project_apply (π : Retraction) (P : MapV ι κ) {x : Space ι} (hx : StdV x) :
    π.project P x = π.vec (P x) := by
  rw [project,← π.lin (mat P) hx,lin_mat]

theorem MapV.ext_units (h : ∀ i, P (unitV i) = Q (unitV i)) : P = Q := by
  have hs : mat P = mat Q := funext fun ij => congrFun (h ij.2) ij.1
  rw [← lin_mat P, ← lin_mat Q, hs]

theorem MapV.ext_std (h : ∀ ⦃x⦄, StdV x → P x = Q x) : P = Q :=
  ext_units fun i => h (unitV_std i)

theorem unitV_eq [DecidableEq ι] (i j : ι) : unitV i j = if j = i then 1 else 0 := by
  simp [unitV,Pi.single_apply]

theorem lin_unit (X : Entries ι κ) (i : κ) (j : ι) : lin X (unitV j) i = X (i,j) :=
  congrFun (mat_lin X) (i,j)

theorem lin_basis [Fintype κ] [DecidableEq ι] (i : κ) (j k : ι) :
    lin (unitV (i,j)) (unitV k) = if k = j then unitV i else 0 := by
  classical
  funext l
  rw [lin_unit]
  by_cases h : k = j <;> simp [h,unitV_eq]

end CubicMin
