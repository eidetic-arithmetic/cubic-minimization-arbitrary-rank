import Squares.AlongHom

/-! One polynomial numerator and one common positive denominator suffice
on both tails. The certificate contains no normalized pencil or inverse. -/

namespace Squares.One.Search
open Filter Polynomial Pencil Curve Sheet Cubic
variable {I : Type} [Fintype I]

theorem clear_curves {n : ℕ} {z : ℤ → I → ℚ} (hz : PolySeq n z) :
    ∃ d : ℤ, 0 < d ∧ ∃ Z : I → Curve, ∀ x : ℤ, castGrid (atVec Z x) = (d:ℚ) • z x := by
  induction hz with
  | const v =>
    obtain ⟨d,hd,w,hw⟩ := common_denominator v
    refine ⟨d,by omega,fun i => k (w i),fun x => ?_⟩
    rw [Int.cast_natCast]; exact hw
  | @add n f g _ _ i j =>
    obtain ⟨a,ha,u,hu⟩ := i
    obtain ⟨b,hb,v,hv⟩ := j
    refine ⟨a*b,by positivity,fun r => k b*u r+k a*v r,fun x => ?_⟩
    funext r
    have ea : (u r x:ℚ) = (a:ℚ)*f x r := congrFun (hu x) r
    have eb : (v r x:ℚ) = (b:ℚ)*g x r := congrFun (hv x) r
    simp only [castGrid,atVec,plus_run,k_run,prod_run,Int.cast_add,Int.cast_mul,
      Pi.smul_apply,smul_eq_mul,Pi.add_apply,ea,eb]
    ring
  | @mulX n f _ i =>
    obtain ⟨a,ha,u,hu⟩ := i
    refine ⟨a,ha,fun r => var*u r,fun x => ?_⟩
    funext r
    have ea : (u r x:ℚ) = (a:ℚ)*f x r := congrFun (hu x) r
    simp only [castGrid,atVec,prod_run,var_run,Int.cast_mul,Pi.smul_apply,smul_eq_mul,ea]
    ring

variable [DecidableEq I] {P : Pencil (I → ℚ)} {F : Sheet I} {s : ℤ[X]} {e : I → ℚ}

theorem margin_exists (g : P.Grid F 0 e) (safe : P.Safe s) (ha : 0 < P.a) (hs : Tall s) :
    ∃ d : ℤ, 0 < d ∧ ∃ Z : I → Curve, ∀ᶠ x in cofinite, MarginTest F s d Z x := by
  obtain ⟨z,p,hz,hp,eq⟩ := safe.corrections
  obtain ⟨d,hd,Z,hZ⟩ := clear_curves hz
  refine ⟨d,hd,Z,?_⟩
  filter_upwards [hs.positive,small_tail hs ha hz hp,
    P.trace_cut hs (show 0 < P.a/16 by positivity) (1/8)] with x hx test tr
  have le : (reserve F x (eval x s):ℚ) ≤ P.a/2*((eval x s:ℤ):ℚ)^2 := by
    rw [reserve_eq g]
    linarith only [tr]
  exact ⟨by exact_mod_cast hx,gap_ready g safe.height ha (eq x).1 (eq x).2 (hZ x) hx test le⟩

namespace Cost
variable (G : Input I) (h : Core G.base) (strict : Bool) (s : Curve)

def Scaled := ∃ d : ℤ, 0 < d ∧ ∃ Z : I → Curve,
  SliceTest (MarginTest (sheet h) s.poly d Z) strict (sheet h) s.poly 1

def scaled : Seek (G.Scaled h strict s) :=
  (Supply.coded ℤ).some fun d => (Seek.check (0 < d)).both
    ((book.vec I).some fun Z => G.testSlice h strict s 1 (G.marginRay h s d Z))

theorem Scaled.clean {G : Input I} {h : Core G.base} {strict : Bool} {s : Curve}
    (a : G.Scaled h strict s) : Clean strict (sheet h) (epi s.poly) := by
  obtain ⟨d,hd,Z,test⟩ := a
  have low : ∀ b ∈ Sheet.graph s.poly, ∀ v, 0 ≤ (sheet h).val b v := by
    rintro ⟨x,t⟩ ht
    change t = eval x s.poly at ht
    exact test.2.1.1 _ ((mem_band _).mpr ⟨ht.ge,by omega⟩)
  exact test.clean (by decide) (fun _ => G.margin_moves h low hd)

end Cost
end Squares.One.Search
