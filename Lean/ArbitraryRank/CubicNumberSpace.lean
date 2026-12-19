import CubicNumbers
import CubicEmbedded

/-! Scalar extension on a finite coordinate space, including descent
with respect to the chosen complex conjugation. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Galois
variable {ι : Type}

abbrev V (ι : Type) := ι → K
abbrev M (ι : Type) := V ι →ₗ[K] V ι
abbrev Dual (ι : Type) := V ι →ₗ[K] K
abbrev Cub (ι : Type) := V ι →ₗ[K] V ι →ₗ[K] Dual ι

def act (g : G) (x : V ι) : V ι := fun i => g (x i)

theorem act_apply (g : G) (x : V ι) (i : ι) : act g x i = g (x i) := rfl
@[simp] theorem act_zero (g : G) : act g (0 : V ι) = 0 := funext fun _ => map_zero g
@[simp] theorem act_add (g : G) (x y : V ι) : act g (x+y) = act g x + act g y :=
  funext fun _ => map_add g _ _
@[simp] theorem act_sub (g : G) (x y : V ι) : act g (x-y) = act g x - act g y :=
  funext fun _ => map_sub g _ _
@[simp] theorem act_neg (g : G) (x : V ι) : act g (-x) = -act g x :=
  funext fun _ => map_neg g _
@[simp] theorem act_smul (g : G) (a : K) (x : V ι) : act g (a • x) = g a • act g x :=
  funext fun _ => map_mul g _ _
@[simp] theorem act_one (x : V ι) : act 1 x = x := rfl
theorem act_mul (g h : G) (x : V ι) : act (g*h) x = act g (act h x) := rfl
@[simp] theorem act_inv (g : G) (x : V ι) : act g⁻¹ (act g x) = x :=
  funext fun _ => g.symm_apply_apply _
@[simp] theorem act_inv' (g : G) (x : V ι) : act g (act g⁻¹ x) = x :=
  funext fun _ => g.apply_symm_apply _
@[simp] theorem act_cc (x : V ι) : act cc (act cc x) = x := funext fun _ => cc_cc _
theorem act_inj (g : G) : Function.Injective (act (ι := ι) g) :=
  fun _ _ h => funext fun i => g.injective (congrFun h i)
theorem act_surj (g : G) : Function.Surjective (act (ι := ι) g) :=
  fun x => ⟨_,act_inv' g x⟩

def twist (g : G) (P : M ι) : M ι where
  toFun x := act g (P (act g⁻¹ x))
  map_add' x y := by simp
  map_smul' t x := by
    change act g (P (act g⁻¹ (t • x))) = t • _
    rw [act_smul,map_smul,act_smul,show g (g⁻¹ t) = t from g.apply_symm_apply t]

theorem twist_apply (g : G) (P : M ι) (x) : twist g P x = act g (P (act g⁻¹ x)) := rfl
@[simp] theorem twist_act (g : G) (P : M ι) (x) : twist g P (act g x) = act g (P x) := by
  rw [twist_apply,act_inv]
@[simp] theorem twist_zero (g : G) : twist g (0 : M ι) = 0 :=
  LinearMap.ext fun _ => act_zero g
@[simp] theorem twist_one (P : M ι) : twist 1 P = P := rfl
theorem twist_mul (g h : G) (P : M ι) : twist (g*h) P = twist g (twist h P) := by
  apply LinearMap.ext;intro x
  simp only [twist_apply,mul_inv_rev,act_mul]
@[simp] theorem twist_inv (g : G) (P : M ι) : twist g⁻¹ (twist g P) = P := by
  rw [← twist_mul,inv_mul_cancel,twist_one]
@[simp] theorem twist_inv' (g : G) (P : M ι) : twist g (twist g⁻¹ P) = P := by
  rw [← twist_mul,mul_inv_cancel,twist_one]
theorem twist_inj (g : G) : Function.Injective (twist (ι := ι) g) :=
  Function.LeftInverse.injective (twist_inv g)
theorem twist_add (g : G) (P Q : M ι) : twist g (P+Q) = twist g P + twist g Q :=
  LinearMap.ext fun _ => act_add ..
theorem twist_sub (g : G) (P Q : M ι) : twist g (P-Q) = twist g P - twist g Q :=
  LinearMap.ext fun _ => act_sub ..
theorem twist_smul (g : G) (a : K) (P : M ι) : twist g (a • P) = g a • twist g P :=
  LinearMap.ext fun _ => act_smul ..
theorem twist_comp (g : G) (P Q : M ι) : twist g (P.comp Q) = (twist g P).comp (twist g Q) :=
  LinearMap.ext fun x => by simp [twist_apply]

open scoped Classical
def e (i : ι) : V ι := fun j => if j = i then 1 else 0
@[simp] theorem act_e (g : G) (i : ι) : act g (e i) = e i := by
  funext j;by_cases h : j = i <;> simp [act_apply,e,h]

def Link (x : Space ι) (v : V ι) : Prop := ∀ i, Rel (x i) (v i)

variable {v w : V ι} {x y : Space ι} {a : ℝ*} {b : K}

namespace Link
theorem alg (h : Link x v) : AlgV x := fun i => (h i).alg
theorem real (h : Link x v) : act cc v = v := funext fun i => (h i).real
theorem zero : Link (0 : Space ι) 0 := fun _ => Corresponds.zero
theorem iff (h : Link x v) (h' : Link y w) : x = y ↔ v = w :=
  ⟨fun he => funext fun i => ((h i).iff (h' i)).mp (congrFun he i),
    fun he => funext fun i => ((h i).iff (h' i)).mpr (congrFun he i)⟩
theorem zero_iff (h : Link x v) : x = 0 ↔ v = 0 := h.iff zero
theorem add (h : Link x v) (h' : Link y w) : Link (x+y) (v+w) :=
  fun i => (h i).add (h' i)
theorem sub (h : Link x v) (h' : Link y w) : Link (x-y) (v-w) :=
  fun i => (h i).sub (h' i)
theorem smul (h : Link x v) (ha : Rel a b) : Link (a • x) (b • v) :=
  fun i => ha.mul (h i)

theorem unit [Fintype ι] (i : ι) : Link (unitV i) (e i) := by
  intro j
  by_cases h : j = i
  · simp only [unitV_eq,e,ite_eq_left h];exact Corresponds.one
  · simp only [unitV_eq,e,ite_eq_right h];exact Corresponds.zero

theorem right (hx : AlgV x) : ∃ v, Link x v := by
  choose v hv using fun i => exists_right (hx i)
  exact ⟨v,hv⟩

theorem left (hv : act cc v = v) : ∃ x, Link x v := by
  choose x hx using fun i => exists_left (a := v i) (congrFun hv i)
  exact ⟨x,hx⟩
end Link

variable [Fintype ι]

theorem e_sum (v : V ι) : ∑ i, v i • e i = v := by
  funext j
  simp [Finset.sum_apply,e]

theorem ext_e {P Q : M ι} (h : ∀ i, P (e i) = Q (e i)) : P = Q := by
  apply LinearMap.ext;intro x
  rw [← e_sum x,map_sum,map_sum]
  simp only [map_smul,h]

theorem twist_finite (P : M ι) : (Set.range (fun g => twist g P)).Finite := by
  let coeff := fun (Q : M ι) (ij : ι × ι) => Q (e ij.1) ij.2
  have hi : Function.Injective coeff := fun _ _ h =>
    ext_e fun i => funext fun j => congrFun h (i,j)
  have hf := Set.Finite.pi' (fun ij : ι × ι => orbit_finite (coeff P ij))
  apply (hf.preimage hi.injOn).subset
  rintro _ ⟨g,rfl⟩ ij
  exact ⟨g,by simp only [coeff,twist_apply,act_e,act_apply]⟩

#print axioms twist_finite
end CubicMin.Galois
