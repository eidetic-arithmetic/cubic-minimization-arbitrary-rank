import BinaryDoubleFactor
import BinaryBoundarySigns

/-! Consecutive unimodular sectors remove all binary critical axes. The
bounded part of the fan lies in the open quadrant of the leading form.
In the terminal sector either the leading form is strictly positive or
diagonal descent applies. -/
namespace BinaryBoundaryMinimum
open CubicPolyhedra IntegerLineOptimizer BinaryCriticalRays BinaryCubicEncoding
open BinaryDegenerateMinimum
open BinaryCoerciveMinimum (PositiveLeading)
abbrev Pair := ℕ × ℕ
abbrev val := BinaryCoerciveMinimum.eval

def shift (p : Coefficients) (k : ℕ) : Coefficients :=
  ⟨⟨p.leading.a+p.leading.b*k+p.leading.c*k^2+p.leading.d*k^3,
     p.leading.b+2*p.leading.c*k+3*p.leading.d*k^2,p.leading.c+3*p.leading.d*k,p.leading.d⟩,
   p.xx,2*p.xx*k+p.xy,p.xx*k^2+p.xy*k+p.yy,p.x,p.x*k+p.y,p.c⟩

def tailMap (k : ℕ) (z : Pair) : Pair := (z.1+k*z.2,z.2)
def wedgeMap (k : ℕ) (z : Pair) : Pair := tailMap k (rightPoint z)
def wedge (p : Coefficients) (k : ℕ) := shear (exchange (shift p k))

theorem tail_eval (p : Coefficients) (k : ℕ) (z : Pair) :
    val (shift p k) z=val p (tailMap k z) := by
  simp [val,BinaryCoerciveMinimum.eval,shift,tailMap,formQ,cubic]; ring

theorem wedge_eval (p : Coefficients) (k : ℕ) (z : Pair) :
    val (wedge p k) z=val p (wedgeMap k z) := (exchange_eval ..).trans (tail_eval ..)

theorem tail_form (p : Coefficients) (k : ℕ) (u v : ℝ) :
    form (shift p k).leading u v=form p.leading (u+k*v) v := by
  simp [form,cubic,shift]; ring

theorem wedge_form (p : Coefficients) (k : ℕ) (u v : ℝ) :
    form (wedge p k).leading u v=form p.leading (v+k*(u+v)) (u+v) := by
  rw [← tail_form]
  simp [wedge,form,cubic,shear,exchange]; ring

def StrictInterior (p : Coefficients) : Prop :=
  ∀ x y : ℝ, 0<x → 0<y → 0<form p.leading x y

theorem wedge_pos (p : Coefficients) (hp : StrictInterior p) (k : ℕ) (hk : 0<k) :
    PositiveLeading (wedge p k).leading := by
  intro u v hu hv hs
  rw [wedge_form]
  apply hp _ _ _ hs
  exact add_pos_of_nonneg_of_pos hv (mul_pos (by exact_mod_cast hk) hs)

theorem positive_axis (p : Coefficients) (hp : StrictInterior p) (k : ℕ) (hk : 0<k)
    (hd : 0<p.leading.d) : PositiveLeading (shift p k).leading := by
  intro u v hu hv hs
  rw [tail_form]
  rcases eq_or_lt_of_le hv with he|h
  · subst v
    have hu' : 0<u := by linarith
    have hd' : (0:ℝ)<p.leading.d := by exact_mod_cast hd
    simpa [form,cubic] using mul_pos hd' (pow_pos hu' 3)
  · apply hp _ _ _ h
    exact add_pos_of_nonneg_of_pos hu (mul_pos (by exact_mod_cast hk) h)

def interiorSolve (p : Coefficients) : Answer Pair :=
  match BinaryCoerciveMinimum.solve p with
  | some x => .minimum x
  | none => .empty

theorem interior_correct (p : Coefficients) (hp : PositiveLeading p.leading) :
    Correct (val p) (fun _ => True) (interiorSolve p) := by
  have h := BinaryCoerciveMinimum.solve_spec p
  cases he : BinaryCoerciveMinimum.solve p with
  | none => rw [he] at h; exact False.elim (h hp)
  | some z => rw [he] at h; simpa [interiorSolve,he,Correct] using h

def terminalSolve (p : Coefficients) : Answer Pair :=
  if BinaryCoerciveMinimum.strict p.leading then interiorSolve p else natSolve (input p)

theorem terminal_correct (p : Coefficients) (h : PositiveLeading p.leading ∨ Admissible p) :
    Correct (val p) (fun _ => True) (terminalSolve p) := by
  unfold terminalSolve
  split <;> rename_i hd
  · exact interior_correct _ ((BinaryCoerciveMinimum.strict_spec _).1 hd)
  · rcases h with h|h
    · exact False.elim (hd ((BinaryCoerciveMinimum.strict_spec _).2 h))
    · apply correct_on (natSolve_correct (input p) (by rwa [collect_input]))
      intro z _; rw [← collect_eval,collect_input]

def Half (k : ℕ) (x : Pair) := k*x.2 ≤ x.1
def Wedge (k : ℕ) (x : Pair) := k*x.2 ≤ x.1 ∧ x.1 ≤ (k+1)*x.2

theorem half_image (k : ℕ) (x : Pair) : Half k x ↔ ∃ z, True ∧ tailMap k z=x := by
  rcases x with ⟨x,y⟩
  constructor
  · intro h
    exact ⟨(x-k*y,y),trivial,Prod.ext (Nat.sub_add_cancel h) rfl⟩
  · rintro ⟨⟨u,v⟩,-,he⟩; rw [← he]; simp [Half,tailMap]

theorem wedge_image (k : ℕ) (x : Pair) : Wedge k x ↔ ∃ z, True ∧ wedgeMap k z=x := by
  rcases x with ⟨x,y⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    change k*y≤x at h₁
    change x≤(k+1)*y at h₂
    rw [Nat.add_mul,one_mul] at h₂
    let v := x-k*y
    have hl : v≤y := by dsimp [v]; omega
    refine ⟨(y-v,v),trivial,?_⟩
    apply Prod.ext <;> simp [wedgeMap,tailMap,rightPoint,Nat.sub_add_cancel hl,v,Nat.sub_add_cancel h₁]
  · rintro ⟨⟨u,v⟩,-,he⟩
    rw [← he]
    simp [Wedge,wedgeMap,tailMap,rightPoint,Nat.add_mul]
    omega

def fan (p : Coefficients) (k : ℕ) : ℕ → Answer Pair
  | 0 => transport (tailMap k) (terminalSolve (shift p k))
  | m+1 => merge (val p) (transport (wedgeMap k) (interiorSolve (wedge p k))) (fan p (k+1) m)
termination_by m => m

theorem fan_correct (p : Coefficients) (hp : StrictInterior p) (k m : ℕ) (hk : 0<k)
    (ht : PositiveLeading (shift p (k+m)).leading ∨ Admissible (shift p (k+m))) :
    Correct (val p) (Half k) (fan p k m) := by
  induction m generalizing k with
  | zero =>
    rw [fan]
    apply transport_correct (D:=fun _ => True) _ (half_image k)
    apply correct_on (terminal_correct (shift p k) (by simpa using ht))
    exact fun _ _ => tail_eval .. 
  | succ m ih =>
    rw [fan]
    have wh : Correct (val p) (Wedge k) (transport (wedgeMap k) (interiorSolve (wedge p k))) := by
      apply transport_correct (D:=fun _ => True) _ (wedge_image k)
      exact correct_on (interior_correct _ (wedge_pos p hp k hk)) (fun _ _ => wedge_eval ..)
    have th := ih (k+1) (by omega) (by simpa only [show k+1+m=k+(m+1) by omega] using ht)
    convert merge_correct wh th using 2
    simp only [Half,Wedge,Nat.add_mul,one_mul]; omega

def depth (p : Coefficients) := BinaryBoundarySigns.width p.leading.b p.leading.c
def halfSolve (p : Coefficients) := fan p 1 (depth p-1)

theorem half_correct (p : Coefficients) (hp : StrictInterior p) (hc : Copositive p.leading)
    (hn : ¬(p.leading.b=0 ∧ p.leading.c=0 ∧ p.leading.d=0)) :
    Correct (val p) (Half 1) (halfSolve p) := by
  let K := depth p
  have hk : 0<K := BinaryBoundarySigns.width_pos _ _
  have hd := hc 1 0 (by norm_num) (by norm_num)
  simp [form,cubic] at hd
  have h₀ : 0≤p.leading.d := by exact_mod_cast hd
  apply fan_correct p hp 1 (K-1) (by decide)
  rw [show 1+(K-1)=K by omega]
  rcases eq_or_lt_of_le h₀ with h|h
  · right
    have hh := BinaryBoundarySigns.at_x_axis p.leading hc h.symm
    have hpos : p.leading.c=0 → 0<p.leading.b := by
      intro hz
      exact lt_of_le_of_ne (hh.2 hz) (fun eq => hn ⟨eq.symm,hz,h.symm⟩)
    have hm := BinaryBoundarySigns.shift_mixed p.leading.b p.leading.c hh.1 hpos
    change 0≤p.leading.b+2*(K:ℚ)*p.leading.c ∧ 0<p.leading.b+2*(K:ℚ)*p.leading.c+p.leading.c at hm
    have hcpos := hp K 1 (by exact_mod_cast hk) (by norm_num)
    have htail : 0<p.leading.a+p.leading.b*K+p.leading.c*K^2 := by
      exact_mod_cast (show 0<(p.leading.a:ℝ)+p.leading.b*K+p.leading.c*K^2 by
        simpa [form,cubic,h.symm] using hcpos)
    simp only [Admissible,middle,shift,←h,zero_mul,mul_zero,add_zero,zero_add]
    constructor
    · exact hh.1
    · constructor <;> nlinarith only [hm.1,hm.2,htail]
  · exact Or.inl (positive_axis p hp K hk h)

def solve (f : Objective 2) := 
  let p := collect f
  merge (val p) (halfSolve p) (transport Prod.swap (halfSolve (exchange p)))

theorem solve_correct (f : Objective 2) (hp : Copositive (collect f).leading)
    (hi : ¬ BinaryDoubleFactor.InteriorZero (collect f).leading)
    (hpure : ¬ ((collect f).leading.b=0 ∧ (collect f).leading.c=0 ∧
      ((collect f).leading.a=0 ∨ (collect f).leading.d=0))) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (solve f) := by
  let p := collect f
  have hs : StrictInterior p := by
    intro x y hx hy
    exact lt_of_le_of_ne (hp _ _ hx.le hy.le) (fun eq => hi ⟨x,y,hx,hy,eq.symm⟩)
  have he (x y : ℝ) : form (exchange p).leading x y=form p.leading y x := by
    simp [form,cubic,exchange]; ring
  have hsc : Copositive (exchange p).leading := fun x y hx hy => (he x y).symm ▸ hp _ _ hy hx
  have hef : StrictInterior (exchange p) := fun x y hx hy => (he x y).symm ▸ hs _ _ hy hx
  have hl := half_correct p hs hp (fun h => hpure ⟨h.1,h.2.1,Or.inr h.2.2⟩)
  have hr := half_correct (exchange p) hef hsc (fun h => hpure ⟨h.2.1,h.1,Or.inl h.2.2⟩)
  have hr' : Correct (val p) (fun z => z.1≤z.2) (transport Prod.swap (halfSolve (exchange p))) := by
    apply transport_correct (D:=Half 1)
    · apply correct_on hr
      intro z _; simp [val,BinaryCoerciveMinimum.eval,exchange,formQ,cubic]; ring
    · rintro ⟨x,y⟩
      constructor
      · intro h; exact ⟨(y,x),by simpa [Half] using h,rfl⟩
      · rintro ⟨⟨u,v⟩,hu,h⟩; simp at h; simp [Half] at hu; omega
  apply correct_on (a:=solve f) (F:=val p)
  · have h := merge_correct hl hr'
    have ht : (fun z : Pair => Half 1 z ∨ z.1≤z.2)=(fun _ => True) := by
      funext z; apply propext; simp only [Half,one_mul]; exact iff_true_intro (le_total ..)
    simpa only [ht] using h
  · exact fun z _ => collect_eval f z

end BinaryBoundaryMinimum
