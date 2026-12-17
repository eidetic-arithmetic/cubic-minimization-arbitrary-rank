import CubicLexExtrema
import CubicPositiveDescent

namespace CubicRationalActiveRows
open RationalProjection CubicRealProjection Filter
open scoped Topology BigOperators
variable {k : ℕ}

def lin (a : Fin k → ℚ) (x : Fin k → ℝ) := ∑ j,(a j:ℝ)*x j

theorem rational {ι : Type*} [Fintype ι] (A : ι → Fin k → ℚ) (b : ι → ℚ) (t : Fin k → ℝ)
    (eq : ∀ i,lin (A i) t=(b i:ℝ)) : ∃ q : Fin k → ℚ,∀ i,lin (A i) (fun j => q j)=(b i:ℝ) := by
  classical
  let row (i : ι) (e : ℚ) : Row k := ⟨fun j => e*A i j,0,e*b i⟩
  let rs := Finset.univ.toList.flatMap fun i : ι => [row i 1,row i (-1)]
  have h (i : ι) (e : ℚ) (w : Fin k → ℝ) : holds (row i e) w ↔ (e:ℝ)*lin (A i) w ≤ (e:ℝ)*b i := by
    simp [holds,value,row,lin,Finset.mul_sum,mul_assoc]
  have spec (r : Row k) : r∈rs ↔ ∃ i,r=row i 1 ∨ r=row i (-1) := by simp [rs,List.mem_flatMap]
  obtain ⟨q,ok⟩ := rational_feasible rs t (fun r hr => by
    obtain ⟨i,rfl|rfl⟩ := (spec _).mp hr <;> rw [h,eq])
  have cast (r : Row k) (hr : r∈rs) : holds r (fun j => q j) := by
    have iq := ok r hr
    simp only [Row.holds,mul_zero,add_zero,dot] at iq
    change ∑ j,(r.coeff j:ℝ)*(q j:ℝ)≤(r.rhs:ℝ); exact_mod_cast iq
  refine ⟨q,fun i => ?_⟩
  have pos := (h i 1 _).mp (cast _ ((spec _).mpr ⟨i,Or.inl rfl⟩))
  have neg := (h i (-1) _).mp (cast _ ((spec _).mpr ⟨i,Or.inr rfl⟩))
  norm_num at pos neg; linarith

def path (x y : Fin k → ℝ) (s : ℝ) := fun i => x i+s*(y i-x i)

theorem lin_path (a : Fin k → ℚ) (t z : Fin k → ℝ) (s : ℝ) :
    lin a (path t z s)=lin a t+s*(lin a z-lin a t) := by
  simp only [lin,path,mul_add,mul_sub,Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply congrArg (_+·); apply Finset.sum_congr rfl; intros; ring

theorem positive_near (t z : Fin k → ℝ) (pos : ∀ i,0<t i) :
    ∀ᶠ s : ℝ in 𝓝 0,∀ i,0<path t z s i := by
  apply eventually_all.mpr; intro i
  have h : ContinuousAt (fun s : ℝ => path t z s i) 0 := by unfold path; fun_prop
  exact h.eventually (lt_mem_nhds (by simpa [path] using pos i))

theorem upper_near (a : ℝ) (b : ℝ) (le : a≤1) (active : a=1 → b=1) :
    ∀ᶠ s : ℝ in 𝓝 0,a+s*(b-a)≤1 := by
  by_cases e : a=1
  · simp [e,active e]
  · have h : ContinuousAt (fun s : ℝ => a+s*(b-a)) 0 := by fun_prop
    exact (h.eventually (gt_mem_nhds (by simpa using lt_of_le_of_ne le e))).mono (fun _ h => h.le)

end CubicRationalActiveRows
