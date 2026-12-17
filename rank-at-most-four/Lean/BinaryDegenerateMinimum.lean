import BinaryCubicEncoding

/-! Exact minimization of binary cubics by diagonal descent into a finite
union of integer lines. The leading form may vanish on either or both axes. -/
namespace BinaryDegenerateMinimum
open CubicPolyhedra IntegerLineOptimizer BinaryCriticalRays RationalProjection
open BinaryCubicEncoding
abbrev Coefficients := BinaryCoerciveMinimum.Objective

/-- The coefficients of x and y and the constant in f(x+1,y+1)-f(x,y). -/
def linearX (p : Coefficients) : ℚ :=
  3*p.leading.d + 2*p.leading.c + p.leading.b + 2*p.xx + p.xy
def linearY (p : Coefficients) : ℚ :=
  3*p.leading.a + 2*p.leading.b + p.leading.c + 2*p.yy + p.xy
def offset (p : Coefficients) : ℚ :=
  p.leading.a+p.leading.b+p.leading.c+p.leading.d+p.xx+p.xy+p.yy+p.x+p.y
def mass (p : Coefficients) : ℚ := |linearX p|+|linearY p|+|offset p|
def middle (p : Coefficients) : ℚ := p.leading.b+p.leading.c

def Admissible (p : Coefficients) : Prop :=
  0≤3*p.leading.d+p.leading.c ∧ 0<middle p ∧ 0≤3*p.leading.a+p.leading.b

instance (p : Coefficients) : Decidable (Admissible p) := by
  unfold Admissible; infer_instance

def width (p : Coefficients) : ℕ := ⌈mass p / middle p⌉₊ + 1

theorem diff (p : Coefficients) (i j : ℕ) :
    BinaryCoerciveMinimum.eval p (i+1,j+1) - BinaryCoerciveMinimum.eval p (i,j) =
      (3*p.leading.d+p.leading.c)*(i:ℚ)^2 + 2*middle p*i*j +
      (3*p.leading.a+p.leading.b)*(j:ℚ)^2 + linearX p*i + linearY p*j + offset p := by
  simp only [BinaryCoerciveMinimum.eval, formQ, cubic, Prod.fst, Prod.snd,
    Nat.cast_add, Nat.cast_one, middle, linearX, linearY, offset]
  ring

theorem controls (p : Coefficients) (hp : Admissible p) (n : ℕ) (hn : width p ≤ n) :
    mass p ≤ middle p * n := by
  have hb : ⌈mass p / middle p⌉₊ ≤ n := by unfold width at hn; omega
  have hc : mass p / middle p ≤ (n:ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hb)
  simpa only [mul_comm] using (div_le_iff₀ hp.2.1).1 hc

theorem step (p : Coefficients) (hp : Admissible p) (i j : ℕ)
    (hi : width p ≤ i) (hj : width p ≤ j) :
    BinaryCoerciveMinimum.eval p (i,j) ≤ BinaryCoerciveMinimum.eval p (i+1,j+1) := by
  apply sub_nonneg.mp
  rw [diff]
  have h₁ := controls p hp i hi
  have h₂ := controls p hp j hj
  have hi' : (1:ℚ) ≤ (i:ℚ) := by
    have : 1 ≤ i := by unfold width at hi; omega
    exact_mod_cast this
  have hx : |offset p|≤middle p * j + linearX p := by
    unfold mass at h₂
    linarith [neg_abs_le (linearX p),abs_nonneg (linearY p)]
  have hy : 0≤middle p * i + linearY p := by
    unfold mass at h₁
    linarith [neg_abs_le (linearY p),abs_nonneg (linearX p),abs_nonneg (offset p)]
  have hxx := mul_nonneg hp.1 (sq_nonneg (i:ℚ))
  have hyy := mul_nonneg hp.2.2 (sq_nonneg (j:ℚ))
  have hx' := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg i : (0:ℚ) ≤ i)
  have hc := mul_le_mul_of_nonneg_left hi' (abs_nonneg (offset p))
  have hy' := mul_nonneg hy (Nat.cast_nonneg j : (0:ℚ) ≤ j)
  nlinarith only [hxx,hyy,hx',hc,hy',neg_abs_le (offset p)]

theorem strip_dominates (p : Coefficients) (hp : Admissible p) (i j : ℕ) :
    ∃ u v : ℕ, (u ≤ width p ∨ v ≤ width p) ∧
      BinaryCoerciveMinimum.eval p (u,v) ≤ BinaryCoerciveMinimum.eval p (i,j) := by
  induction i generalizing j with
  | zero => exact ⟨0,j,Or.inl (Nat.zero_le _),le_rfl⟩
  | succ i ih =>
    cases j with
    | zero => exact ⟨i+1,0,Or.inr (Nat.zero_le _),le_rfl⟩
    | succ j =>
      by_cases hi : i+1 ≤ width p
      · exact ⟨i+1,j+1,Or.inl hi,le_rfl⟩
      by_cases hj : j+1 ≤ width p
      · exact ⟨i+1,j+1,Or.inr hj,le_rfl⟩
      obtain ⟨u,v,hs,hv⟩ := ih j
      exact ⟨u,v,hs,hv.trans (step p hp i j (by omega) (by omega))⟩

def verticalAnchors (b : ℕ) : List (Point 2) :=
  (List.range (b+1)).map fun (u : ℕ) => ![(u:ℤ),0]
def horizontalAnchors (b : ℕ) : List (Point 2) :=
  (List.range (b+1)).map fun (v : ℕ) => ![0,(v:ℤ)]

abbrev vertical : Point 2 := ![0,1]
abbrev horizontal : Point 2 := ![1,0]
abbrev quadrant := BinaryQuadraticMinimum.quadrant

def solve (f : Objective 2) : Answer (Point 2) :=
  let b := width (collect f)
  merge (evaluate f) (solveLines f quadrant vertical (verticalAnchors b))
    (solveLines f quadrant horizontal (horizontalAnchors b))

theorem solve_correct (f : Objective 2) (hf : Admissible (collect f)) :
    Correct (evaluate f) (fun z => 0≤z 0 ∧ 0≤z 1) (solve f) := by
  let b := width (collect f)
  have hc := merge_correct (solveLines_correct f quadrant vertical (verticalAnchors b))
    (solveLines_correct f quadrant horizontal (horizontalAnchors b))
  apply BinaryQuadraticMinimum.dominated hc
  · intro z hz
    rcases hz with h|h <;> exact (BinaryQuadraticMinimum.quadrant_spec _).1 h.1
  · rintro z ⟨h₀,h₁⟩
    obtain ⟨u,v,hs,hv⟩ := strip_dominates (collect f) hf (z 0).toNat (z 1).toNat
    have he : point ((z 0).toNat,(z 1).toNat)=z := by
      funext k; fin_cases k <;> simp [point,Int.toNat_of_nonneg,h₀,h₁]
    rw [collect_eval,collect_eval,he] at hv
    refine ⟨point (u,v),?_,hv⟩
    have hq : inPoly quadrant (rational (point (u,v))) :=
      (BinaryQuadraticMinimum.quadrant_spec _).2 (by simp [point])
    rcases hs with hu|hv'
    · left
      refine ⟨hq,![(u:ℤ),0],(show (![(u:ℤ),0]:Point 2) ∈ verticalAnchors b by
        unfold verticalAnchors; exact List.mem_map.mpr ⟨u,List.mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩),
        (v:ℤ),?_⟩
      funext k; fin_cases k <;> simp [line,vertical,point]
    · right
      refine ⟨hq,![0,(v:ℤ)],(show (![0,(v:ℤ)]:Point 2) ∈ horizontalAnchors b by
        unfold horizontalAnchors; exact List.mem_map.mpr ⟨v,List.mem_range.mpr (Nat.lt_succ_of_le hv'),rfl⟩),
        (u:ℤ),?_⟩
      funext k; fin_cases k <;> simp [line,horizontal,point]

def toPair (z : Point 2) : ℕ × ℕ := ((z 0).toNat,(z 1).toNat)

theorem point_pair {z : Point 2} (hz : 0≤z 0 ∧ 0≤z 1) : point (toPair z)=z := by
  funext k; fin_cases k <;> simp [point,toPair,Int.toNat_of_nonneg,hz.1,hz.2]

theorem correct_on {X : Type*} {F G : X → ℚ} {D : X → Prop} {a : Answer X}
    (h : Correct F D a) (he : ∀ x, D x → F x=G x) : Correct G D a := by
  cases a with
  | empty => exact h
  | minimum x =>
    refine ⟨h.1,fun y hy => ?_⟩
    rw [← he x h.1,← he y hy]; exact h.2 y hy
  | unbounded =>
    intro B; obtain ⟨x,hx,hb⟩ := h B
    exact ⟨x,hx,(he x hx) ▸ hb⟩

def natSolve (f : Objective 2) := transport toPair (solve f)

theorem natSolve_correct (f : Objective 2) (h : Admissible (collect f)) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (natSolve f) := by
  apply transport_correct (D:=fun z => 0≤z 0 ∧ 0≤z 1)
  · exact correct_on (solve_correct f h) (fun z hz => by rw [point_pair hz])
  · rintro ⟨u,v⟩
    refine ⟨fun _ => ⟨point (u,v),by simp [point],by simp [point,toPair]⟩,fun _ => trivial⟩

def input (p : Coefficients) : CubicPolyhedra.Objective 2 :=
  [(p.leading.a,.cubic 1 1 1),(p.leading.b,.cubic 0 1 1),
   (p.leading.c,.cubic 0 0 1),(p.leading.d,.cubic 0 0 0),
   (p.xx,.quadratic 0 0),(p.xy,.quadratic 0 1),(p.yy,.quadratic 1 1),
   (p.x,.linear 0),(p.y,.linear 1),(p.c,.constant)]

theorem collect_input (p : Coefficients) : collect (input p)=p := by
  obtain ⟨⟨a,b,c,d⟩,xx,xy,yy,x,y,k⟩ := p
  norm_num [collect,coeff,bideg,input,Prod.ext_iff]

def exchange (p : Coefficients) : Coefficients :=
  ⟨⟨p.leading.d,p.leading.c,p.leading.b,p.leading.a⟩,p.yy,p.xy,p.xx,p.y,p.x,p.c⟩

def shear (p : Coefficients) : Coefficients :=
  ⟨⟨p.leading.a+p.leading.b+p.leading.c+p.leading.d,
     p.leading.b+2*p.leading.c+3*p.leading.d, p.leading.c+3*p.leading.d,p.leading.d⟩,
   p.xx,2*p.xx+p.xy,p.xx+p.xy+p.yy,p.x,p.x+p.y,p.c⟩

def leftPoint (z : ℕ × ℕ) : ℕ × ℕ := (z.1+z.2,z.2)
def rightPoint (z : ℕ × ℕ) : ℕ × ℕ := (z.2,z.1+z.2)

theorem shear_eval (p : Coefficients) (z : ℕ × ℕ) :
    BinaryCoerciveMinimum.eval (shear p) z = BinaryCoerciveMinimum.eval p (leftPoint z) := by
  simp only [BinaryCoerciveMinimum.eval,shear,leftPoint,formQ,cubic,Nat.cast_add]; ring

theorem exchange_eval (p : Coefficients) (z : ℕ × ℕ) :
    BinaryCoerciveMinimum.eval (shear (exchange p)) z = BinaryCoerciveMinimum.eval p (rightPoint z) := by
  simp only [BinaryCoerciveMinimum.eval,shear,exchange,rightPoint,formQ,cubic,Nat.cast_add]; ring

def sectorSolve (f : Objective 2) : Answer (ℕ × ℕ) :=
  let p := collect f
  merge (fun z => evaluate f (point z))
    (transport leftPoint (natSolve (input (shear p))))
    (transport rightPoint (natSolve (input (shear (exchange p)))))

theorem sectorSolve_correct (f : Objective 2) (hl : Admissible (shear (collect f)))
    (hr : Admissible (shear (exchange (collect f)))) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) (sectorSolve f) := by
  have left := natSolve_correct (input (shear (collect f))) (by rwa [collect_input])
  have right := natSolve_correct (input (shear (exchange (collect f)))) (by rwa [collect_input])
  let F := fun z => evaluate f (point z)
  have hL : Correct F (fun z => z.2 ≤ z.1)
      (transport leftPoint (natSolve (input (shear (collect f))))) := by
    apply transport_correct (D:=fun _ => True)
    · apply correct_on left; intro z _
      dsimp [F]; rw [← collect_eval,collect_input,shear_eval,collect_eval]
    · rintro ⟨u,v⟩
      constructor
      · intro h; exact ⟨(u-v,v),trivial,Prod.ext (by dsimp [leftPoint]; omega) rfl⟩
      · rintro ⟨⟨s,t⟩,-,h⟩
        simp [leftPoint] at h; omega
  have hR : Correct F (fun z => z.1 ≤ z.2)
      (transport rightPoint (natSolve (input (shear (exchange (collect f)))))) := by
    apply transport_correct (D:=fun _ => True)
    · apply correct_on right; intro z _
      dsimp [F]; rw [← collect_eval,collect_input,exchange_eval,collect_eval]
    · rintro ⟨u,v⟩
      constructor
      · intro h; exact ⟨(v-u,u),trivial,Prod.ext rfl (by dsimp [rightPoint]; omega)⟩
      · rintro ⟨⟨s,t⟩,-,h⟩
        simp [rightPoint] at h; omega
  have h := merge_correct hL hR
  simpa only [show (fun z : ℕ × ℕ => z.2 ≤ z.1 ∨ z.1 ≤ z.2)=(fun _ => True) from
    funext (fun z => propext ⟨fun _ => trivial,fun _ => le_total _ _⟩)] using h

def checkedSolve (f : Objective 2) : Option (Answer (ℕ × ℕ)) :=
  if Admissible (collect f) then some (natSolve f)
  else if Admissible (shear (collect f)) ∧ Admissible (shear (exchange (collect f))) then some (sectorSolve f)
  else none

theorem checkedSolve_sound (f : Objective 2) {a} (h : checkedSolve f=some a) :
    Correct (fun z => evaluate f (point z)) (fun _ => True) a := by
  unfold checkedSolve at h
  split at h
  · cases h; exact natSolve_correct _ ‹_›
  · split at h
    · cases h; rename_i hs; exact sectorSolve_correct _ hs.1 hs.2
    · contradiction

/-- For every nonzero leading form (x-y)²(sx+ty) with s,t nonnegative,
both sectors satisfy the descent test. All six lower coefficients are free. -/
theorem interior_double_ray (f : Objective 2) (s t : ℚ) (hs : 0≤s) (ht : 0≤t)
    (hst : 0<s+t) (h : (collect f).leading = ⟨t,s-2*t,t-2*s,s⟩) :
    ∃ a, checkedSolve f=some a ∧ Correct (fun z => evaluate f (point z)) (fun _ => True) a := by
  have hsec : Admissible (shear (collect f)) ∧ Admissible (shear (exchange (collect f))) := by
    simp only [Admissible,middle,shear,exchange,h]
    constructor <;> constructor
    all_goals try constructor
    all_goals linarith
  by_cases hd : Admissible (collect f)
  · exact ⟨_,by simp [checkedSolve,hd],natSolve_correct f hd⟩
  · exact ⟨_,by simp [checkedSolve,hd,hsec],sectorSolve_correct f hsec.1 hsec.2⟩

end BinaryDegenerateMinimum
