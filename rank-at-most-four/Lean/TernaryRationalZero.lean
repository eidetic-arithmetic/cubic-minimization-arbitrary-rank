import TernarySecondOrder
import TernaryCriticalDirection

/-! An unconditional optimizer on the entire class of copositive leading forms
whose only zero ray is rational and lies in the open orthant. The direction
is found from the sparse input. Lower-degree coefficients are unrestricted. -/
namespace TernaryRationalZero
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySlices TernarySecondOrder
open CubicDifferences TernaryLineDescent TernaryCriticalDirection
open Filter Topology

def castPoint (v : Point 3) : Fin 3 → ℝ := fun i => v i
def jetTerm (v x : Fin 3 → ℝ) : Monomial 3 → ℝ
  | .cubic i j k => x i*v j*v k+v i*x j*v k+v i*v j*x k
  | _ => 0
noncomputable def derivH (f : Objective 3) (v x : Fin 3 → ℝ) :=
  (f.map fun t => (t.1:ℝ)*jetTerm v x t.2).sum

theorem derivative (f : Objective 3) (v x : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => form f (fun i => v i+t*x i)) (derivH f v x) 0 := by
  induction f with
  | nil => simpa [form,derivH] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change HasDerivAt (fun t : ℝ => (c:ℝ)*monH m (fun i => v i+t*x i)+form ts (fun i => v i+t*x i))
      ((c:ℝ)*jetTerm v x m+derivH ts v x) 0
    apply HasDerivAt.add _ ih
    apply HasDerivAt.const_mul
    have hd (i : Fin 3) : HasDerivAt (fun t : ℝ => v i+t*x i) (x i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (x i)).const_add (v i)
    cases m with
    | cubic i j k =>
      convert ((hd i).mul (hd j)).mul (hd k) using 1 <;> simp [monH,jetTerm,mul_add,add_mul]
    | _ => exact hasDerivAt_const _ _

theorem gradient_zero (f : Objective 3) (hc : copositive f) {v : Fin 3 → ℝ}
    (hv : ∀ i,0<v i) (hz : form f v=0) (x : Fin 3 → ℝ) : derivH f v x=0 := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,0<v i+t*x i := by
    apply Filter.eventually_all.2
    intro i
    have ht : Continuous (fun t : ℝ => v i+t*x i) := by fun_prop
    exact ht.continuousAt.eventually (lt_mem_nhds (by simpa using hv i))
  apply IsLocalMin.hasDerivAt_eq_zero _ (derivative f v x)
  filter_upwards [near] with t ht
  simp only [zero_mul,add_zero,hz]
  exact hc _ (fun i => (ht i).le)

theorem second_identity (f : Objective 3) (v x : Point 3) :
    (evaluate (delta (delta f v) v) x:ℝ)=
      6*form f (castPoint v)+2*derivH f (castPoint v) (castPoint x)+2*quad f (castPoint v) := by
  simp only [delta_eval]
  induction f with
  | nil => simp [evaluate,form,derivH,quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    have hm : (m.eval (x+v+v):ℝ)-2*(m.eval (x+v):ℝ)+(m.eval x:ℝ) =
        6*monH m (castPoint v)+2*jetTerm (castPoint v) (castPoint x) m+2*monQ m (castPoint v) := by
      cases m <;> simp [Monomial.eval,monH,jetTerm,monQ,castPoint] <;> ring
    simp only [evaluate,List.map_cons,List.sum_cons,form,derivH,quad] at ih ⊢
    push_cast at ih ⊢
    linear_combination ih+(c:ℝ)*hm

theorem singular_second (f : Objective 3) (hc : copositive f) (v : Point 3)
    (hv : ∀ i,0<v i) (hz : lead f v=0) (x : Point 3) :
    evaluate (delta (delta f v) v) x=2*lowQ f v := by
  have he : form f (castPoint v)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hz
  have hg := gradient_zero f hc (v:=castPoint v) (fun i => by change (0:ℝ)<v i; exact_mod_cast hv i) he (castPoint x)
  have hh := second_identity f v x
  rw [he,hg,show quad f (castPoint v)=(lowQ f v:ℝ) from (lowQ_eq ..).symm] at hh
  simp only [mul_zero,zero_add] at hh
  exact_mod_cast hh

theorem quad_scale (f : Objective 3) (v : Fin 3 → ℝ) (r : ℝ) :
    quad f (r • v)=r^2*quad f v := by
  induction f with
  | nil => simp [quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*monQ m _+quad ts _=r^2*((c:ℝ)*monQ m v+quad ts v)
    rw [ih]; cases m <;> simp [monQ,Pi.smul_apply,smul_eq_mul] <;> ring

def oneRay (f : Objective 3) := copositive f ∧ ∃ v : Point 3,(∀ i,0<v i) ∧ lead f v=0 ∧
    ∀ x : Fin 3 → ℝ,(∀ i,0 ≤ x i) → x≠0 → form f x=0 → ∃ t : ℝ,0<t ∧ x=t • castPoint v

def found (f : Objective 3) (v : Point 3) := (∀ i,0<v i) ∧ lead f v=0
instance (f : Objective 3) (v : Point 3) : Decidable (found f v) :=
  inferInstanceAs (Decidable ((∀ i,0<v i) ∧ lead f v=0))

theorem find_terminates (f : Objective 3) (h : oneRay f) : ∃ v,found f v := by
  obtain ⟨v,hv,hz,_⟩ := h.2; exact ⟨v,hv,hz⟩
def direction (f : Objective 3) (h : oneRay f) := Encodable.choose (find_terminates f h)

theorem next_positive (f : Objective 3) (h : oneRay f) {w : Point 3} (hw : found f w)
    (hq : 0<lowQ f w) : positiveAtZeros f := by
  obtain ⟨v,_,_,hu⟩ := h.2
  have hpos (i) : (0:ℝ)<castPoint w i := by change (0:ℝ)<w i; exact_mod_cast hw.1 i
  have hn : castPoint w≠0 := by intro hh; have := hpos 0; simp [hh] at this
  have he : form f (castPoint w)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hw.2
  obtain ⟨s,hs,hsw⟩ := hu (castPoint w) (fun i => (hpos i).le) hn he
  have hqw : 0<quad f (castPoint w) := by unfold castPoint; rw [← lowQ_eq]; exact_mod_cast hq
  rw [hsw,quad_scale] at hqw
  have hav := pos_of_mul_pos_right hqw (sq_nonneg s)
  intro x hx hz
  have hnx : x≠0 := by rintro rfl; obtain ⟨i,hi⟩ := hx.2; simp at hi
  obtain ⟨t,ht,rfl⟩ := hu x (fun i => (hx.1 i).1) hnx hz
  rw [quad_scale]; exact mul_pos (sq_pos_of_pos ht) hav

def solve (f : Objective 3) (h : oneRay f) : Answer (Point 3) :=
  let v := direction f h
  if hq : 0<lowQ f v then TernarySecondOrder.solve f h.1
    (next_positive f h (Encodable.choose_spec (find_terminates f h)) hq)
  else if lowQ f v<0 then .unbounded else linearFibers f v

theorem solve_correct (f : Objective 3) (h : oneRay f) :
    Correct (evaluate f) nonneg (solve f h) := by
  let v := direction f h
  have hv : found f v := Encodable.choose_spec (find_terminates f h)
  have hn : nonneg v := fun i => (hv.1 i).le
  have he := singular_second f h.1 v hv.1 hv.2
  have hnz : v≠0 := by intro hz; have hh := hv.1 0; rw [hz] at hh; exact (lt_irrefl 0) hh
  by_cases hp : 0<lowQ f v
  · simpa only [solve,show direction f h=v from rfl,dif_pos hp] using
      TernarySecondOrder.solve_correct f h.1 (next_positive f h hv hp)
  by_cases hl : lowQ f v<0
  · simp only [solve,show direction f h=v from rfl,dif_neg hp,if_pos hl]
    intro B
    obtain ⟨k,hk⟩ := sequence_down (fun k : ℕ => evaluate f (line 0 v k)) _ _
      (show 2*lowQ f v<0 by linarith) (step_rule f v 0 _ he) B
    exact ⟨_,ray_nonneg (y:=0) (fun _ => le_rfl) hn k,hk⟩
  · simp only [solve,show direction f h=v from rfl,dif_neg hp,if_neg hl]
    apply linearFibers_correct f hnz hn
    intro x
    have ht := he x; rw [delta_eval] at ht; linarith

end TernaryRationalZero
