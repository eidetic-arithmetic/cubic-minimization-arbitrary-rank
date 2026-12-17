import TernaryRationalZero
import TernaryBoundaryDescent
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Translation of the deep orthant removes every smooth leading zero,
including whole families on its boundary. Only projectively singular zeros
with nonpositive quadratic part can obstruct this reduction. -/
namespace TernaryCriticalTail
open CubicPolyhedra CubicOrthantReduction CubicDifferences IntegerLineOptimizer
open TernaryLeading TernaryCoercive TernarySecondOrder TernaryRationalZero
open TernarySlices TernaryLineDescent TernaryCriticalDirection TernaryBoundaryDescent
open TernaryCoerciveCells Filter Topology

def offset (B : ℕ) : Point 3 := fun _ => B
def shift (f : Objective 3) (B : ℕ) := f ++ delta f (offset B)

theorem shift_eval (f : Objective 3) (B : ℕ) (x : Point 3) :
    evaluate (shift f B) x=evaluate f (x+offset B) := by rw [shift,eval_append,delta_eval]; ring

theorem shift_lead (f : Objective 3) (B : ℕ) (x : Fin 3 → ℝ) :
    form (shift f B) x=form f x := by
  rw [shift,leading_append]
  have h : form (delta f (offset B)) x=0 := by
    unfold form
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have hh := delta_low f (offset B) t ht
    rcases t with ⟨c,m⟩
    cases m <;> simp_all [monH,QuadraticPullback.Low]
  rw [h,add_zero]

theorem quad_append (f g : Objective 3) (x : Fin 3 → ℝ) :
    quad (f++g) x=quad f x+quad g x := by simp [quad]

theorem quad_scaled (f : Objective 3) (c : ℚ) (x : Fin 3 → ℝ) :
    quad (scale c f) x=(c:ℝ)*quad f x := by
  induction f with
  | nil => simp [quad,scale]
  | cons t ts ih =>
    change ((c*t.1:ℚ):ℝ)*monQ t.2 x+quad (scale c ts) x=(c:ℝ)*((t.1:ℝ)*monQ t.2 x+quad ts x)
    rw [Rat.cast_mul,ih]; ring

theorem shift_quad (f : Objective 3) (B : ℕ) (x : Fin 3 → ℝ) :
    quad (shift f B) x=quad f x+(B:ℝ)*derivH f x 1 := by
  rw [shift,quad_append]; congr 1
  induction f with
  | nil => simp [delta,quad,derivH]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change quad (scale c (deltaTerm (offset B) m)++delta ts (offset B)) x=
      (B:ℝ)*((c:ℝ)*jetTerm x 1 m+derivH ts x 1)
    rw [quad_append,quad_scaled,ih]
    cases m <;> simp [offset,deltaTerm,quad,monQ,jetTerm] <;> ring

theorem inward_nonneg (f : Objective 3) (hc : copositive f) {x u : Fin 3 → ℝ}
    (hx : ∀ i,0 ≤ x i) (hu : ∀ i,0 ≤ u i) (hz : form f x=0) : 0 ≤ derivH f x u := by
  apply ge_of_tendsto (derivative f x u).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0<t := ht
  have he := hc (fun i => x i+t*u i) (fun i => add_nonneg (hx i) (mul_nonneg hp.le (hu i)))
  simpa [hz,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hp.le) he

theorem deriv_mix (f : Objective 3) (x y : Fin 3 → ℝ) (a b : ℝ) :
    derivH f x (fun i => a+b*y i)=a*derivH f x 1+b*derivH f x y := by
  induction f with
  | nil => simp [derivH]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*jetTerm x _ m+derivH ts x _=a*((c:ℝ)*jetTerm x 1 m+derivH ts x 1)+
      b*((c:ℝ)*jetTerm x y m+derivH ts x y)
    rw [ih]; cases m <;> simp [jetTerm] <;> ring

theorem inward_zero (f : Objective 3) (hc : copositive f) {x : Fin 3 → ℝ}
    (hx : ∀ i,0 ≤ x i) (hz : form f x=0) (hg : derivH f x 1=0) (y : Fin 3 → ℝ) :
    derivH f x y=0 := by
  let a := ∑ i,|y i|
  have hb (i) : |y i| ≤ a := Finset.single_le_sum (f:=fun j => |y j|) (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  have hp := inward_nonneg f hc hx (u:=fun i => a+1*y i) (fun i => by change 0≤a+1*y i; linarith only [hb i,neg_le_abs (y i)]) hz
  have hn := inward_nonneg f hc hx (u:=fun i => a+(-1)*y i) (fun i => by change 0≤a+(-1)*y i; linarith only [hb i,le_abs_self (y i)]) hz
  rw [deriv_mix,hg] at hp hn; linarith

def adverse (f : Objective 3) (x : Fin 3 → ℝ) := face x ∧ form f x=0 ∧
  (∀ y,derivH f x y=0) ∧ quad f x ≤ 0

theorem regular_tail (f : Objective 3) (hc : copositive f) (hn : ¬∃ x,adverse f x) :
    ∃ B : ℕ,positiveAtZeros (shift f B) := by
  let K := {x : Fin 3 → ℝ | face x} ∩ {x | form f x=0} ∩ {x | quad f x ≤ 0}
  have hK : IsCompact K := (compact_face.inter_right (isClosed_eq (form_cont f) continuous_const)).inter_right
    (isClosed_le (quad_cont f) continuous_const)
  let d := fun x : Fin 3 → ℝ => derivH f x 1
  have hd : Continuous d := by
    have he : d=fun x => quad (shift f 1) x-quad f x := by
      funext x; dsimp [d]; rw [shift_quad]; simp
    rw [he]; exact (quad_cont _).sub (quad_cont _)
  by_cases hne : K.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
    obtain ⟨v,hv,hq⟩ := hK.exists_isMinOn hne (quad_cont f).continuousOn
    have hu₀ := inward_nonneg f hc (fun i => (hu.1.1.1 i).1) (u:=1) (fun _ => zero_le_one) hu.1.2
    have hdu : 0<d u := by
      apply lt_of_le_of_ne hu₀
      intro hh
      exact hn ⟨u,hu.1.1,hu.1.2,inward_zero f hc (fun i => (hu.1.1.1 i).1) hu.1.2 hh.symm,hu.2⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (-quad f v/d u)
    have hb := (div_lt_iff₀ hdu).1 hB
    refine ⟨B,fun x hx hz => ?_⟩
    rw [shift_lead] at hz
    rw [shift_quad]
    by_cases hm : x∈K
    · have h₁ := mul_le_mul_of_nonneg_left (hmin hm) (Nat.cast_nonneg (α:=ℝ) B)
      have h₂ : quad f v ≤ quad f x := hq hm
      change _ ≤ (B:ℝ)*derivH f x 1 at h₁
      linarith only [hb,h₁,h₂]
    · have hpos : 0<quad f x := lt_of_not_ge (fun h => hm ⟨⟨hx,hz⟩,h⟩)
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) (inward_nonneg f hc
        (fun i => (hx.1 i).1) (u:=1) (fun _ => zero_le_one) hz))
  · refine ⟨0, fun x hx hz => ?_⟩
    rw [shift_lead] at hz
    rw [shift_quad]; simp only [Nat.cast_zero,zero_mul,add_zero]
    exact lt_of_not_ge (fun h => hne ⟨x,⟨hx,hz⟩,h⟩)


/-- A rational test for the inward derivative, obtained from the exact translated quadratic. -/
theorem delta_quad (f : Objective 3) (v : Point 3) :
    (lowQ (delta f 1) v:ℝ)=derivH f (castPoint v) 1 := by
  have h := shift_quad f 1 (castPoint v)
  rw [shift,quad_append] at h
  rw [lowQ_eq]
  change quad (delta f (offset 1)) (castPoint v)=_
  simp only [Nat.cast_one,one_mul] at h
  linarith only [h]

def critical (f : Objective 3) (v : Point 3) := v≠0 ∧ nonneg v ∧ lead f v=0 ∧
  lowQ (delta f 1) v=0 ∧ lowQ f v ≤ 0
instance (f : Objective 3) (v : Point 3) : Decidable (critical f v) :=
  inferInstanceAs (Decidable (v≠0 ∧ (∀ i,0≤v i) ∧ lead f v=0 ∧ lowQ (delta f 1) v=0 ∧ lowQ f v≤0))

def rationalWitness (f : Objective 3) := (∃ x,adverse f x) → ∃ v,critical f v

def fiberAnswer (f : Objective 3) (v : Point 3) : Answer (Point 3) :=
  if lowQ f v<0 then .unbounded else linearFibers f v

theorem fiber_correct (f : Objective 3) (hc : copositive f) {v : Point 3} (hv : critical f v) :
    Correct (evaluate f) nonneg (fiberAnswer f v) := by
  obtain ⟨hne,hn,hz,hg,hq⟩ := hv
  have he : form f (castPoint v)=0 := by unfold castPoint; rw [← lead_eq]; exact_mod_cast hz
  have h₁ : derivH f (castPoint v) 1=0 := by rw [← delta_quad]; exact_mod_cast hg
  have h₂ := inward_zero f hc (x:=castPoint v) (fun i => by change (0:ℝ)≤v i; exact_mod_cast hn i) he h₁
  have hdiff (x : Point 3) : evaluate (delta (delta f v) v) x=2*lowQ f v := by
    have h := second_identity f v x
    rw [he,h₂,show quad f (castPoint v)=(lowQ f v:ℝ) from (lowQ_eq ..).symm] at h
    simp only [mul_zero,zero_add] at h
    exact_mod_cast h
  unfold fiberAnswer
  split <;> rename_i h
  · intro b
    obtain ⟨k,hk⟩ := sequence_down (fun k : ℕ => evaluate f (line 0 v k)) _ _
      (show 2*lowQ f v<0 by linarith) (step_rule f v 0 _ hdiff) b
    exact ⟨_,ray_nonneg (y:=0) (fun _ => le_rfl) hn k,hk⟩
  · apply linearFibers_correct f hne hn
    intro x; have ht := hdiff x; rw [delta_eval] at ht; linarith

def deep (f : Objective 3) (B : ℕ) (p : ℕ × ℕ) : Answer (Point 3) :=
  .minimum (boxMinimum (shift f B) (bound (shift f B) p)+offset B)

theorem deep_correct (f : Objective 3) (hc : copositive f) (B : ℕ) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) :
    Correct (evaluate f) (fun x => ∀ i,(B:ℤ)≤x i) (deep f B p) := by
  let g := shift f B
  let u := boxMinimum g (bound g p)
  have hcop : copositive g := fun x hx => by rw [show g=shift f B from rfl,shift_lead]; exact hc x hx
  have box := box_spec g (bound g p)
  have hmin (x : Point 3) (hx : nonneg x) : evaluate g u ≤ evaluate g x := by
    by_cases ht : (bound g p:ℤ)<top x
    · exact (box.2 0 ⟨fun _ => le_rfl,fun _ => Int.natCast_nonneg _⟩).trans (TernarySecondOrder.outside g hcop p h x hx ht)
    · exact box.2 x ⟨hx,fun i => ((top_spec x).1 i).trans (le_of_not_gt ht)⟩
  refine ⟨fun i => ?_,fun x hx => ?_⟩
  · change (B:ℤ)≤u i+B; have hh : 0≤u i := box.1.1 i; omega
  · let y := x-offset B
    have hy : nonneg y := fun i => sub_nonneg.mpr (hx i)
    have hh := hmin y hy
    change evaluate (shift f B) u≤evaluate (shift f B) y at hh
    rw [shift_eval,shift_eval,show y+offset B=x from sub_add_cancel ..] at hh
    exact hh

def tailAnswer (f : Objective 3) (B : ℕ) (p : ℕ × ℕ) : Answer (Point 3) :=
  merge (evaluate f) (boundary f B) (deep f B p)

theorem tail_correct (f : Objective 3) (hc : copositive f) (B : ℕ) (p : ℕ × ℕ)
    (h : admissible (shift f B) p) : Correct (evaluate f) nonneg (tailAnswer f B p) := by
  convert merge_correct (union_correct f _ (faces_rank (stripWidth B))) (deep_correct f hc B p h) using 2
  rename_i x; rw [faces_spec]
  constructor
  · intro hx
    by_cases ht : ∀ i,(B:ℤ)≤x i
    · exact Or.inr ht
    · push_neg at ht; obtain ⟨i,hi⟩ := ht; left; refine ⟨hx,i,?_⟩
      simpa [stripWidth] using (show x i<((B+1:ℕ):ℤ) by omega)
  · rintro (h|h)
    · exact h.1
    · exact fun i => (Int.natCast_nonneg _).trans (h i)

/-- The two searches use only rational arithmetic. The proof of the promise is erased. -/
abbrev Certificate := Sum (ℕ × ℕ × ℕ) (Point 3)
def passes (f : Objective 3) : Certificate → Prop
  | .inl (B,p) => admissible (shift f B) p
  | .inr v => critical f v
instance (f : Objective 3) (z : Certificate) : Decidable (passes f z) := by
  cases z with
  | inl p => exact inferInstanceAs (Decidable (admissible (shift f p.1) p.2))
  | inr v => exact inferInstanceAs (Decidable (critical f v))

theorem exists_certificate (f : Objective 3) (hc : copositive f) (hr : rationalWitness f) :
    ∃ w,passes f w := by
  by_cases ha : ∃ x,adverse f x
  · obtain ⟨v,hv⟩ := hr ha; exact ⟨.inr v,hv⟩
  · obtain ⟨B,hp⟩ := regular_tail f hc ha
    have hcop : copositive (shift f B) := fun x hx => by rw [shift_lead]; exact hc x hx
    obtain ⟨p,hs⟩ := TernarySecondOrder.terminates _ hcop hp
    exact ⟨.inl (B,p),hs⟩

def run (f : Objective 3) : Certificate → Answer (Point 3)
  | .inl (B,p) => tailAnswer f B p
  | .inr v => fiberAnswer f v
def solve (f : Objective 3) (hc : copositive f) (hr : rationalWitness f) : Answer (Point 3) :=
  run f (Encodable.choose (exists_certificate f hc hr))

theorem solve_correct (f : Objective 3) (hc : copositive f) (hr : rationalWitness f) :
    Correct (evaluate f) nonneg (solve f hc hr) := by
  let z := Encodable.choose (exists_certificate f hc hr)
  have hz : passes f z := Encodable.choose_spec (exists_certificate f hc hr)
  change Correct _ _ (run f z)
  cases he : z with
  | inl p => rw [he] at hz; exact tail_correct f hc p.1 p.2 hz
  | inr v => rw [he] at hz; exact fiber_correct f hc hz


def rationalRay (x : Fin 3 → ℝ) := ∃ (t : ℝ) (v : Point 3),0<t ∧ x=t • castPoint v

theorem rational_witness_of_ray (f : Objective 3) {x : Fin 3 → ℝ} (hx : adverse f x)
    (h : rationalRay x) : ∃ v,critical f v := by
  obtain ⟨t,v,ht,rfl⟩ := h
  obtain ⟨hf,hz,hs,hq⟩ := hx
  have hn (i) : 0≤v i := by
    have hnn := (hf.1 i).1
    change 0≤t*(v i:ℝ) at hnn
    exact_mod_cast nonneg_of_mul_nonneg_right hnn ht
  have hv : v≠0 := by
    rintro rfl
    obtain ⟨i,hi⟩ := hf.2
    simp [castPoint] at hi
  have scale_lead := form_scale f (castPoint v) t
  change form f (fun i => t*castPoint v i)=0 at hz
  rw [scale_lead] at hz
  have hL := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ht.ne')
  have hQ := hq
  rw [quad_scale] at hQ
  have hqv := nonpos_of_mul_nonpos_right hQ (sq_pos_of_pos ht)
  have dg : derivH f (t • castPoint v) 1=t^2*derivH f (castPoint v) 1 := by
    have s := shift_quad f 1 (t • castPoint v)
    have u := shift_quad f 1 (castPoint v)
    rw [quad_scale,quad_scale] at s
    simp only [Nat.cast_one,one_mul] at s u
    rw [u] at s
    linarith only [s,show t^2*(quad f (castPoint v)+derivH f (castPoint v) 1)=
      t^2*quad f (castPoint v)+t^2*derivH f (castPoint v) 1 by ring]
  have hd := hs 1
  rw [dg] at hd
  have hdv := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ ht.ne')
  refine ⟨v,hv,hn,?_,?_,?_⟩
  · change form f (fun i => (v i:ℝ))=0 at hL
    rw [← lead_eq] at hL; exact_mod_cast hL
  · rw [← delta_quad] at hdv; exact_mod_cast hdv
  · change quad f (fun i => (v i:ℝ))≤0 at hqv
    rw [← lowQ_eq] at hqv; exact_mod_cast hqv

theorem rational_witness (f : Objective 3)
    (h : ∀ x,adverse f x → rationalRay x) : rationalWitness f := by
  rintro ⟨x,hx⟩; exact rational_witness_of_ray f hx (h x hx)

end TernaryCriticalTail
