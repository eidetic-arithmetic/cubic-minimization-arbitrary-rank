import CubicCellBitBounds
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Caratheodory

namespace CubicMinorVertices
open Matrix Set Filter Topology
variable {n : ℕ} {ι : Type*} [Fintype ι]
abbrev V (n : ℕ) := Fin n → ℝ

def value (a : Fin n → ℤ) (x : V n) := ∑ j,(a j:ℝ)*x j
def feasible (A : ι → Fin n → ℤ) (b : ι → ℤ) : Set (V n) :=
  {x | ∀ i,value (A i) x≤b i}

theorem value_shift (a : Fin n → ℤ) (x y : V n) (t : ℝ) :
    value a (x+t • y)=value a x+t*value a y := by
  simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,mul_left_comm]

/-- The active rows at an extreme point have trivial common kernel. -/
theorem active_kernel (A : ι → Fin n → ℤ) (b : ι → ℤ) (x : V n)
    (extreme : x∈(feasible A b).extremePoints ℝ) (v : V n)
    (zero : ∀ i,value (A i) x=(b i:ℝ) → value (A i) v=0) : v=0 := by
  have feasible_near : ∀ᶠ t : ℝ in 𝓝 0,x+t • v∈feasible A b := by
    apply eventually_all.mpr; intro i
    by_cases eq : value (A i) x=(b i:ℝ)
    · exact Eventually.of_forall fun t => by rw [value_shift,zero i eq,eq]; simp
    · have lt := lt_of_le_of_ne (extreme.1 i) eq
      have h : Tendsto (fun t : ℝ => value (A i) x+t*value (A i) v) (𝓝 0) (𝓝 (value (A i) x)) :=
        by simpa using (show ContinuousAt (fun t : ℝ => value (A i) x+t*value (A i) v) 0 from
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt).tendsto
      filter_upwards [h.eventually (gt_mem_nhds lt)] with t ht
      rw [value_shift]; exact ht.le
  have minus := (continuous_neg.continuousAt : ContinuousAt (fun t : ℝ => -t) 0).preimage_mem_nhds
    (by simpa using feasible_near : {t : ℝ | x+t • v∈feasible A b}∈𝓝 (-0:ℝ))
  obtain ⟨t,tp,hp,hm⟩ := ((frequently_gt_nhds (a:=(0:ℝ))).and_eventually (feasible_near.and minus)).exists
  have mid : x∈openSegment ℝ (x+t • v) (x+(-t) • v) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i; change (1/2:ℝ)*(x i+t*v i)+(1/2:ℝ)*(x i+(-t)*v i)=x i; ring
  have eq := (extreme.2 hp hm mid).1
  exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left tp.ne'

theorem independent_rows (A : ι → Fin n → ℤ) (b : ι → ℤ) (x : V n)
    (extreme : x∈(feasible A b).extremePoints ℝ) :
    ∃ r : Fin n → ι,Function.Injective r ∧ (∀ j,value (A (r j)) x=(b (r j):ℝ)) ∧
      (Matrix.of (fun i j => A (r i) j)).det≠0 := by
  classical
  let I := {i : ι // value (A i) x=(b i:ℝ)}
  let M : Matrix I (Fin n) ℝ := fun i j => (A i.val j:ℝ)
  have inj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv =>
      active_kernel A b x extreme v (fun i hi => congrFun hv (⟨i,hi⟩ : I))))
  have dim : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row))=n := by
    rw [show M.row=M.transpose.col from rfl,←Matrix.rank_eq_finrank_span_cols,Matrix.rank_transpose]
    exact (LinearMap.finrank_range_of_inj inj).trans (by simp)
  obtain ⟨rows,mem,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row)
  let eq := finCongr dim
  choose f hf using mem
  let r (j : Fin n) : ι := (f (eq.symm j)).val
  let B : Matrix (Fin n) (Fin n) ℤ := fun i => A (r i)
  let R := (Int.castRingHom ℝ).mapMatrix B
  have li : LinearIndependent ℝ R.row := by
    have same : R.row=rows ∘ eq.symm := by ext i j; exact congrFun (hf (eq.symm i)) j
    rw [same]; exact ind.comp eq.symm eq.symm.injective
  have rinj : Function.Injective r := fun i j h => li.injective (show R.row i=R.row j from funext (fun k => congrArg (fun t => (A t k:ℝ)) h))
  refine ⟨r,rinj,fun i => (f (eq.symm i)).property,?_⟩
  have nz := ((R.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_rows_iff_isUnit.mp li)).ne_zero
  change B.det≠0
  intro z; apply nz; rw [show R.det=(Int.castRingHom ℝ) B.det from ((Int.castRingHom ℝ).map_det B).symm,z,map_zero]

def height (n S : ℕ) := n.size*n+S

theorem small_vertex (A : ι → Fin n → ℤ) (b : ι → ℤ) (S : ι → ℕ)
    (ha : ∀ i j,|A i j|≤(2:ℤ)^(S i)) (hb : ∀ i,|b i|≤(2:ℤ)^(S i))
    (x : V n) (extreme : x∈(feasible A b).extremePoints ℝ) :
    ∃ (d : ℤ) (u : Fin n → ℤ),0<d ∧ d≤2^height n (∑ i,S i) ∧
      (∀ i,|u i|≤2^height n (∑ i,S i)) ∧ ∀ i,(u i:ℝ)=(d:ℝ)*x i := by
  classical
  obtain ⟨r,rinj,tight,nz⟩ := independent_rows A b x extreme
  let B : Matrix (Fin n) (Fin n) ℤ := fun i => A (r i)
  let h : Fin n → ℤ := fun i => b (r i)
  let R := (Int.castRingHom ℝ).mapMatrix B
  have rhs : R.mulVec x=fun i => (h i:ℝ) := funext fun i => tight i
  have cap : (∑ j,S (r j))≤∑ i,S i := by
    rw [←Finset.sum_image (f:=S) (g:=r) (s:=Finset.univ) (fun _ _ _ _ eq => rinj eq)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have bound (D : Matrix (Fin n) (Fin n) ℤ) (hd : ∀ i j,|D i j|≤(2:ℤ)^(S (r i))) :
      |D.det|≤2^height n (∑ i,S i) := by
    exact (CubicCellBitBounds.minor_bits D (fun i => S (r i)) hd).trans (pow_le_pow_right₀ (by decide) (Nat.add_le_add_left cap _))
  have small := bound B (fun i => ha (r i))
  have cu (i) : |B.cramer h i|≤2^height n (∑ i,S i) := by
    rw [Matrix.cramer_apply]; apply bound; intro j l
    rw [Matrix.updateCol_apply]; split <;> first | exact hb _ | exact ha _ _
  have eq (i) : (B.cramer h i:ℝ)=(B.det:ℝ)*x i := by
    have castC : (B.cramer h i:ℝ)=R.cramer (fun j => (h j:ℝ)) i := by
      rw [Matrix.cramer_apply,Matrix.cramer_apply,show ((B.updateCol i h).det:ℝ)=_ from (Int.castRingHom ℝ).map_det _]
      congr 1; ext j l; simp [R,Matrix.updateCol_apply,apply_ite Int.cast]
    rw [castC,←rhs,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
    change R.det*x i=(B.det:ℝ)*x i
    rw [show R.det=(B.det:ℝ) from ((Int.castRingHom ℝ).map_det B).symm]
  by_cases pos : 0<B.det
  · exact ⟨B.det,B.cramer h,pos,(le_abs_self _).trans small,cu,eq⟩
  · have neg : B.det<0 := lt_of_le_of_ne (le_of_not_gt pos) nz
    refine ⟨-B.det,-(B.cramer h),neg_pos.mpr neg,(neg_le_abs _).trans small,fun i => ?_,fun i => ?_⟩
    · simpa using cu i
    · simp [eq]

theorem finite_vertices (A : ι → Fin n → ℤ) (b : ι → ℤ) (S : ι → ℕ)
    (ha : ∀ i j,|A i j|≤(2:ℤ)^(S i)) (hb : ∀ i,|b i|≤(2:ℤ)^(S i)) :
    ((feasible A b).extremePoints ℝ).Finite := by
  let H : ℤ := 2^height n (∑ i,S i)
  let D := Set.Icc (1:ℤ) H
  let U := Set.Icc (fun _ : Fin n => -H) (fun _ : Fin n => H)
  let decode (p : ℤ × (Fin n → ℤ)) : V n := fun i => (p.2 i:ℝ)/(p.1:ℝ)
  have fin := ((Set.finite_Icc (1:ℤ) H).prod (Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-H) H))).image decode
  apply fin.subset
  intro x hx
  obtain ⟨d,u,pos,dh,uh,eq⟩ := small_vertex A b S ha hb x hx
  refine ⟨(d,u),⟨⟨by omega,dh⟩,fun i => abs_le.mp (uh i)⟩,?_⟩
  funext i; change (u i:ℝ)/(d:ℝ)=x i; rw [eq,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]

theorem feasible_convex (A : ι → Fin n → ℤ) (b : ι → ℤ) : Convex ℝ (feasible A b) := by
  intro x hx y hy s t sn tn st i
  have lin : value (A i) (s • x+t • y)=s*value (A i) x+t*value (A i) y := by
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm]
  rw [lin]; calc
    _ ≤ s*(b i:ℝ)+t*(b i:ℝ) := add_le_add (mul_le_mul_of_nonneg_left (hx i) sn) (mul_le_mul_of_nonneg_left (hy i) tn)
    _ = _ := by rw [←add_mul,st,one_mul]

/-- On any compact rational polyhedron, Carathéodory's independent vertices
can be chosen with small common denominators and integer numerator vectors. -/
theorem small_simplex (A : ι → Fin n → ℤ) (b : ι → ℤ) (S : ι → ℕ)
    (ha : ∀ i j,|A i j|≤(2:ℤ)^(S i)) (hb : ∀ i,|b i|≤(2:ℤ)^(S i))
    (compact : IsCompact (feasible A b)) {x : V n} (hx : x∈feasible A b) :
    ∃ (l : ℕ) (v : Fin l → V n) (w : Fin l → ℝ) (d : Fin l → ℤ) (u : Fin l → Fin n → ℤ),
      AffineIndependent ℝ v ∧ (∀ j,0<w j) ∧ (∑ j,w j)=1 ∧ (∑ j,w j • v j)=x ∧
      ∀ j,v j∈(feasible A b).extremePoints ℝ ∧ 0<d j ∧ d j≤2^height n (∑ i,S i) ∧
        (∀ i,|u j i|≤2^height n (∑ i,S i)) ∧ ∀ i,(u j i:ℝ)=(d j:ℝ)*v j i := by
  classical
  let E := (feasible A b).extremePoints ℝ
  have closed := (finite_vertices A b S ha hb).isClosed_convexHull
  have hull := closure_convexHull_extremePoints compact (feasible_convex A b)
  rw [closed.closure_eq] at hull
  obtain ⟨J,inst,v,w,mem,ind,pos,total,rebuild⟩ := eq_pos_convex_span_of_mem_convexHull (hull.symm ▸ hx)
  letI := inst
  let e := (Fintype.equivFin J).symm
  have verts (j : Fin (Fintype.card J)) := mem (Set.mem_range_self (e j))
  choose d u hd hu hn he using fun j => small_vertex A b S ha hb _ (verts j)
  refine ⟨_,v ∘ e,w ∘ e,d,u,ind.comp_embedding e.toEmbedding,fun j => pos _,?_,?_,fun j => ⟨verts j,hd j,hu j,hn j,he j⟩⟩
  · exact (Equiv.sum_comp e w).trans total
  · exact (Equiv.sum_comp e (fun j => w j • v j)).trans rebuild

end CubicMinorVertices
