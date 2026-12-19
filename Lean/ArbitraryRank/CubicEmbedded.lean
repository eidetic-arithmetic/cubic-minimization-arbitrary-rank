import CubicHomogeneous
import CubicShort
import CubicSearch

/-! Embedding the finite lattice data into the ordered field. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι κ η : Type} {x y : Space ι} {M : MapV ι κ}

def zvec (a : ι → ℤ) : Space ι := fun i => (a i : ℝ*)

theorem zvec_zed (a : ι → ℤ) : ZedV (zvec a) := fun _ => ⟨_,rfl⟩
theorem ZedV.exact (hx : ZedV x) : ∃ a, zvec a = x := by
  choose a ha using hx
  exact ⟨a,funext fun i => (ha i).symm⟩

theorem zvec_injective : Function.Injective (zvec (ι := ι)) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

theorem zvec_add (a b : ι → ℤ) : zvec (a+b) = zvec a + zvec b := by
  funext i; simp [zvec]
theorem zvec_sub (a b : ι → ℤ) : zvec (a-b) = zvec a - zvec b := by
  funext i; simp [zvec]
@[simp] theorem zvec_zero : zvec (0 : ι → ℤ) = 0 := by funext i;simp [zvec]

theorem ZedV.add (hx : ZedV x) (hy : ZedV y) : ZedV (x+y) := fun i => (hx i).add (hy i)
theorem ZedV.sub (hx : ZedV x) (hy : ZedV y) : ZedV (x-y) := fun i => (hx i).sub (hy i)
theorem ZedV.smul {a} (hx : ZedV x) (ha : Zed a) : ZedV (a • x) := fun i => ha.mul (hx i)
theorem Zed.sum {σ : Type*} {s : Finset σ} {f : σ → ℝ*}
    (h : ∀ i ∈ s, Zed (f i)) : Zed (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Zed.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ZedV.sum {σ : Type*} {s : Finset σ} {u : σ → Space ι}
    (h : ∀ i ∈ s, ZedV (u i)) : ZedV (∑ i ∈ s, u i) := by
  intro j
  rw [Finset.sum_apply]
  exact Zed.sum fun i hi => h i hi j

theorem RatV.hor (h : RatV x) : RatV (CubicMin.hor x) := by
  rintro (_|i)
  · exact Zed.zero.rat
  · exact h i
theorem RatV.aff (h : RatV x) : RatV (CubicMin.aff x) := by
  rintro (_|i)
  · exact Zed.one.rat
  · exact h i
theorem StdV.hor (h : StdV x) : StdV (CubicMin.hor x) := by
  rintro (_|i)
  · exact Std.zero
  · exact h i

def RatMap (M : MapV ι κ) : Prop := ∀ ⦃x⦄, RatV x → RatV (M x)
def ZMap (M : MapV ι κ) : Prop := ∀ ⦃x⦄, ZedV x → ZedV (M x)
def Primitive (M : MapV ι κ) : Prop := ∀ ⦃x⦄, ZedV (M x) → ZedV x

theorem RatMap.comp {N : MapV η ι} (h : RatMap M) (hn : RatMap N) :
    RatMap (M.comp N) := fun _ hx => h (hn hx)
theorem ZMap.comp {N : MapV η ι} (h : ZMap M) (hn : ZMap N) :
    ZMap (M.comp N) := fun _ hx => h (hn hx)
theorem ZMap.id : ZMap (LinearMap.id : Op ι) := fun _ h => h
theorem Primitive.id : Primitive (LinearMap.id : Op ι) := fun _ h => h
theorem Primitive.comp {N : MapV η ι} (h : Primitive M) (hn : Primitive N) :
    Primitive (M.comp N) := fun _ hx => hn (h hx)

variable [Fintype ι]

theorem RatMap.row (h : RatMap M) (i : κ) : RatL ((coord i).comp M) :=
  fun j => h (unitV_zed j).rat i

theorem RatMap.alg (h : RatMap M) : AlgMap M := fun _ hx i => (h.row i).alg hx
theorem RatMap.std (h : RatMap M) : StdMap M := h.alg.std

theorem ZMap.row (h : ZMap M) (i : κ) : IntL ((coord i).comp M) :=
  fun j => h (unitV_zed j) i

theorem ZMap.rat (h : ZMap M) : RatMap M := fun _ hx i => (h.row i).rat.eval hx

theorem ZMap.hint (h : ZMap M) (hx : HIntV x) : HIntV (M x) := fun i => (h.row i).hint hx

theorem zmap_emit {u : ι → Space κ} (hu : ∀ i, ZedV (u i)) : ZMap (emit u) := by
  intro x hx
  rw [emit_apply]
  exact ZedV.sum fun i _ => (hu i).smul (hx i)

theorem IntL.eval {l : Form ι} (h : IntL l) (hx : ZedV x) : Zed (l x) := by
  rw [Form.expand]
  exact Zed.sum fun i _ => (hx i).mul (h i)

end CubicMin
