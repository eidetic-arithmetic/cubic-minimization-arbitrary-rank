import TernaryCriticalTail

/-! An adverse singular direction on a rational ray or a two-generator
rational cone of singular zeros has an integral witness. The solver needs
neither the generators nor a supplied decomposition. -/
namespace TernaryRationalCones
open CubicPolyhedra TernaryLeading TernaryRationalZero TernarySecondOrder TernaryCriticalTail TernarySlices

def cross (f : Objective 3) (u v : Point 3) := lowQ f (u+v)-lowQ f u-lowQ f v

theorem quadratic_on_cone (f : Objective 3) (u v : Point 3) (a b : ℝ) :
    quad f (fun i => a*castPoint u i+b*castPoint v i)=
      a^2*(lowQ f u:ℝ)+a*b*(cross f u v:ℝ)+b^2*(lowQ f v:ℝ) := by
  unfold cross
  push_cast
  simp only [lowQ_eq]
  induction f with
  | nil => simp [quad]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    simp only [quad,List.map_cons,List.sum_cons] at ih ⊢
    cases m <;> simp only [monQ,castPoint,Pi.add_apply,Int.cast_add] at ih ⊢ <;> linear_combination ih

/-- A singular cone is described over the reals, with integral generators. -/
def zeroCone (f : Objective 3) (u v : Point 3) := nonneg u ∧ u≠0 ∧ nonneg v ∧ v≠0 ∧
  ∀ a b : ℝ,0≤a → 0≤b →
    let x := fun i => a*castPoint u i+b*castPoint v i
    form f x=0 ∧ ∀ y,derivH f x y=0

def inCone (u v : Point 3) (x : Fin 3 → ℝ) := ∃ a b : ℝ,0≤a ∧ 0≤b ∧
  x=fun i => a*castPoint u i+b*castPoint v i

theorem from_parts {f : Objective 3} {w : Point 3} (hn : nonneg w) (hne : w≠0)
    (h : form f (castPoint w)=0 ∧ ∀ y,derivH f (castPoint w) y=0) (hq : lowQ f w≤0) :
    critical f w := by
  refine ⟨hne,hn,?_,?_,hq⟩
  · have he := h.1
    change form f (fun i => (w i:ℝ))=0 at he
    rw [← lead_eq] at he; exact_mod_cast he
  · have he := h.2 1
    rw [← delta_quad] at he; exact_mod_cast he

theorem cone_witness (f : Objective 3) {u v : Point 3} (hc : zeroCone f u v)
    {x : Fin 3 → ℝ} (hx : adverse f x) (hin : inCone u v x) : ∃ w,critical f w := by
  obtain ⟨hu,hu',hv,hv',hcone⟩ := hc
  by_cases hA : lowQ f u≤0
  · exact ⟨u,from_parts hu hu' (by simpa using hcone 1 0 zero_le_one le_rfl) hA⟩
  by_cases hC : lowQ f v≤0
  · exact ⟨v,from_parts hv hv' (by simpa using hcone 0 1 le_rfl zero_le_one) hC⟩
  let A := lowQ f u
  let B := cross f u v
  let C := lowQ f v
  have ha : (0:ℝ)<(A:ℝ) := by exact_mod_cast lt_of_not_ge hA
  have hc : (0:ℝ)<(C:ℝ) := by exact_mod_cast lt_of_not_ge hC
  obtain ⟨a,b,ha',hb',rfl⟩ := hin
  have hab : a≠0 ∨ b≠0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hx.1.2
    simp [h.1,h.2] at hi
  have hq := hx.2.2.2
  rw [quadratic_on_cone] at hq
  change a^2*(A:ℝ)+a*b*(B:ℝ)+b^2*(C:ℝ)≤0 at hq
  have hpa : 0<a := by
    apply lt_of_le_of_ne ha'
    intro hh; subst a; simp only [ne_eq,not_true_eq_false,false_or] at hab
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_add] at hq
    exact (not_lt_of_ge hq) (mul_pos (sq_pos_of_ne_zero hab) hc)
  have hb : (B:ℝ)<0 := by
    by_contra! hh
    have h₁ := mul_pos (sq_pos_of_pos hpa) ha
    have h₂ := mul_nonneg (mul_nonneg ha' hb') hh
    have h₃ := mul_nonneg (sq_nonneg b) hc.le
    linarith only [hq,h₁,h₂,h₃]
  let r : ℚ := -B/(2*C)
  have hCq : 0<C := by exact_mod_cast hc
  have hr : 0<r := div_pos (neg_pos.mpr (by exact_mod_cast hb)) (by positivity)
  have hrelation : 2*(C:ℝ)*(r:ℝ)= -(B:ℝ) := by
    dsimp [r]; push_cast; field_simp; ring
  have hvalue : (A:ℝ)+(r:ℝ)*B+(r:ℝ)^2*C≤0 := by
    have he : a^2*(A:ℝ)+a*b*(B:ℝ)+b^2*(C:ℝ)=
        a^2*((A:ℝ)+(r:ℝ)*B+(r:ℝ)^2*C)+(C:ℝ)*(b-a*(r:ℝ))^2 := by
      linear_combination a*(b-a*(r:ℝ))*hrelation
    rw [he] at hq
    have hss := mul_nonneg hc.le (sq_nonneg (b-a*(r:ℝ)))
    exact nonpos_of_mul_nonpos_right (by linarith only [hq,hss]) (sq_pos_of_pos hpa)
  let w : Point 3 := fun i => (r.den:ℤ)*u i+r.num*v i
  have hD : (0:ℝ)<(r.den:ℝ) := by exact_mod_cast r.den_pos
  have hD' : (0:ℤ)<(r.den:ℤ) := by exact_mod_cast r.den_pos
  have hN : 0≤r.num := Rat.num_nonneg.mpr hr.le
  have hw (i) : 0≤w i := add_nonneg (mul_nonneg hD'.le (hu i)) (mul_nonneg hN (hv i))
  have hne : w≠0 := by
    intro h
    apply hu'; funext i
    have hz := congrFun h i
    change (r.den:ℤ)*u i+r.num*v i=0 at hz
    have h₁ := mul_nonneg hN (hv i)
    by_contra! hh
    have := mul_pos hD' (lt_of_le_of_ne (hu i) (Ne.symm hh))
    omega
  have hn : (r.num:ℝ)=(r.den:ℝ)*(r:ℝ) := by
    have hh := Rat.num_div_den r
    have eq : (r.num:ℚ)=r*r.den := (div_eq_iff (by exact_mod_cast r.den_nz)).1 hh
    exact_mod_cast eq.trans (mul_comm ..)
  have he : castPoint w=fun i => (r.den:ℝ)*castPoint u i+(r.num:ℝ)*castPoint v i := by
    funext i; simp [castPoint,w]
  have hz := hcone (r.den:ℝ) (r.num:ℝ) hD.le (by exact_mod_cast hN)
  rw [← he] at hz
  refine ⟨w,from_parts hw hne hz ?_⟩
  have heq := quadratic_on_cone f u v (r.den:ℝ) (r.num:ℝ)
  rw [← he,hn] at heq
  change quad f (castPoint w)=_*(A:ℝ)+_*(B:ℝ)+_*(C:ℝ) at heq
  have bound := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r.den:ℝ)) hvalue
  have hwq : quad f (castPoint w)≤0 := by nlinarith only [bound,heq]
  change quad f (fun i => (w i:ℝ))≤0 at hwq; rw [← lowQ_eq] at hwq; exact_mod_cast hwq

theorem rational_witness_of_cones (f : Objective 3)
    (h : ∀ x,adverse f x → ∃ u v,zeroCone f u v ∧ inCone u v x) : rationalWitness f := by
  rintro ⟨x,hx⟩; obtain ⟨u,v,huv,he⟩ := h x hx
  exact cone_witness f huv hx he

end TernaryRationalCones
