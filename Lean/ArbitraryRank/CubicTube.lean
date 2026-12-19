import CubicAdapt
import CubicCone

/-! From a bounded displacement and a bounded weighted energy to a
single large pencil. The bookkeeping includes small or vanishing
directions and permits unboundedly many possible relative scales. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι σ : Type} {f : Marked ι} {P : Space ι → Prop} {x q v a : Space ι}
  {T : ℝ*} {t : Space σ}

theorem LimV.add {u v : Space ι} (hu : LimV u) (hv : LimV v) : LimV (u+v) :=
  fun i => (hu i).add (hv i)
theorem LimV.sub {u v : Space ι} (hu : LimV u) (hv : LimV v) : LimV (u-v) :=
  fun i => (hu i).sub (hv i)
theorem LimV.smul {u : Space ι} {a : ℝ*} (hu : LimV u) (ha : Lim a) : LimV (a • u) :=
  fun i => ha.mul (hu i)

theorem lim_emit [Fintype σ] {u : σ → Space ι} (hu : ∀ i, StdV (u i)) (ht : LimV t) :
    LimV (emit u t) := by
  intro j
  rw [emit_apply,Finset.sum_apply]
  exact Lim.sum fun i _ => (ht i).mul (hu i j).lim

structure Directions (f : Marked ι) (P : Space ι → Prop) (a : Space ι) : Prop where
  real : StdV a
  base : f.time a = 1
  alg : ∀ ⦃u⦄, P u → AlgV u
  time : ∀ ⦃u⦄, P u → f.time u = 0
  psd : ∀ ⦃u⦄, P u → f.PSD u
  orth : ∀ ⦃u v⦄, P u → P v → ∀ x, f.B u v x = 0
  zero : ∀ ⦃u⦄, P u → f.B u a a = 0

structure Tube (f : Marked ι) (P : Space ι → Prop) (x q : Space ι) : Prop where
  gen : Conic P q
  finite : LimV (x-q)
  cost : Lim (f.B q x x)

namespace Decomposition
variable (d : Decomposition P q)

theorem expansion (f : Marked ι) (x y : Space ι) :
    f.B q x y = ∑ i, d.t i * f.B (d.ray i) x y := by
  conv_lhs => rw [← d.eq,emit_apply]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem maximum (h : Directions f P a) (he : LimV (x-q)) (hx : ¬LimV x) :
    ∃ i, Huge (d.t i) ∧ ∀ j, d.t j ≤ d.t i := by
  have ht : ¬LimV d.t := by
    intro ht
    have hl := lim_emit (fun i => (h.alg (d.good i)).std) ht
    rw [d.eq] at hl
    exact hx (by simpa only [sub_add_cancel] using he.add hl)
  obtain ⟨i,hi⟩ := not_forall.mp ht
  obtain ⟨j,-,hj⟩ := Finset.univ.exists_max_image d.t ⟨i,Finset.mem_univ _⟩
  exact ⟨j,(huge_of_nonneg (d.pos i).le hi).mono (hj i (Finset.mem_univ _)),
    fun k => hj k (Finset.mem_univ _)⟩

def pencil (h : Directions f P a) (ht : Huge T) (hm : ∀ i, d.t i ≤ T) : Pencil f d.Ind T where
  dir := d.ray
  size i := max 1 (d.t i)
  pos _ := lt_max_of_lt_left zero_lt_one
  height := ht
  bound i := (ht.slow Lim.one).of_le (div_nonneg (le_max_of_le_left zero_le_one) ht.pos.le)
    ((div_le_one ht.pos).mpr (max_le (ht Lim.one).le (hm i)))
  std i := (h.alg (d.good i)).std
  semidef i := h.psd (d.good i)
  orth i j := h.orth (d.good i) (d.good j)

theorem finite_cost (h : Directions f P a) (hc : Lim (f.B q v v)) (i) :
    Lim (d.t i * f.B (d.ray i) v v) := by
  have hn (j) : 0 ≤ d.t j * f.B (d.ray j) v v := mul_nonneg (d.pos j).le (h.psd (d.good j) v)
  rw [d.expansion f] at hc
  exact hc.of_le (hn i) (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ _))

theorem energy [Fintype ι] (h : Directions f P a) (hf : f.Real)
    (ht : Huge T) (hm : ∀ i, d.t i ≤ T) (he : LimV v) (hc : Lim (f.B q v v)) :
    (d.pencil h ht hm).Energy v := by
  intro i
  change Slow T (max 1 (d.t i) * f.B (d.ray i) v v)
  apply ht.slow
  rcases le_total 1 (d.t i) with h1|h1
  · rw [max_eq_right h1]; exact d.finite_cost h hc i
  · rw [max_eq_left h1,one_mul]
    exact (hf.2.eval (h.alg (d.good i)).std.near he.near he.near).lim

include d in
theorem silent (h : Directions f P a) (y : Space ι) : f.B q q y = 0 := by
  rw [d.expansion]
  apply Finset.sum_eq_zero
  intro i _
  have hz : f.B (d.ray i) q y = 0 := by
    rw [f.swap,d.expansion]
    exact Finset.sum_eq_zero fun j _ => by rw [h.orth (d.good j) (d.good i),mul_zero]
  rw [hz,mul_zero]

theorem column [Fintype ι] (h : Directions f P a) (hf : f.Real)
    (ht : Huge T) (hm : ∀ i, d.t i ≤ T) (hx : Tube f P x q) :
    (d.pencil h ht hm).Column x := by
  let p := d.pencil h ht hm
  let c := fun i => d.t i / p.size i
  have hq : p.long c = q := by
    rw [p.long_eq]
    simp only [c,div_mul_cancel₀ _ (p.pos _).ne']
    exact d.eq
  have hs : SlowV T c := fun i => (ht.slow Lim.one).of_le
    (div_nonneg (d.pos i).le (p.pos i).le) ((div_le_one (p.pos i)).mpr (le_max_right _ _))
  have hc : Lim (f.B q (x-q) (x-q)) := by
    simp only [map_sub,LinearMap.sub_apply,f.swap' q x q,d.silent h,sub_zero]
    exact hx.cost
  exact ⟨c,x-q,by rw [hq,add_sub_cancel],hs,SlowV.of_lim ht hx.finite,
    d.energy h hf ht hm hx.finite hc⟩

end Decomposition
#print axioms Decomposition.column
end CubicMin
