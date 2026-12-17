import BinaryCoerciveMinimum
import CubicPolyhedra

/-! Exact minimization on the integer quadrant for
A x² + (b y + c)x + T(y), T an arbitrary rational cubic.
This includes every rational binary quadratic. -/
namespace BinaryQuadraticMinimum
open IntegerLineOptimizer CubicPolyhedra RationalProjection

structure Data where
  A : ℚ
  b : ℚ
  c : ℚ
  tail : RatCubic
deriving Repr

def Data.value (p : Data) (x y : ℤ) : ℚ :=
  p.A*x^2+(p.b*y+p.c)*x+p.tail.eval y

def Data.poly (p : Data) : Objective 2 :=
  [(p.A,.quadratic 0 0),(p.b,.quadratic 0 1),(p.c,.linear 0),
   (p.tail.a,.cubic 1 1 1),(p.tail.b,.quadratic 1 1),(p.tail.c,.linear 1),(p.tail.d,.constant)]

theorem poly_eval (p : Data) (z : Point 2) : evaluate p.poly z=p.value (z 0) (z 1) := by
  simp [Data.poly,evaluate,Monomial.eval,Data.value,RatCubic.eval]; ring

def quadrant : List (Inequality 2) := [⟨![-1,0],0⟩,⟨![0,-1],0⟩]
theorem quadrant_spec (z : Point 2) : inPoly quadrant (rational z) ↔ 0≤z 0 ∧ 0≤z 1 := by
  simp [inPoly,quadrant,dot,Fin.sum_univ_two,rational]

abbrev LineData := Point 2 × Point 2
def covered (ls : List LineData) (z : Point 2) : Prop :=
  inPoly quadrant (rational z) ∧ ∃ l∈ls, ∃ t, line l.1 l.2 t=z

def minimizeLines (p : Data) : List LineData → Answer (Point 2)
  | [] => .empty
  | l::ls => merge (evaluate p.poly) (solveLine p.poly quadrant l.1 l.2) (minimizeLines p ls)

theorem minimizeLines_spec (p : Data) (ls : List LineData) :
    Correct (evaluate p.poly) (covered ls) (minimizeLines p ls) := by
  induction ls with
  | nil => simp [minimizeLines,Correct,covered]
  | cons l ls ih =>
    convert merge_correct (solveLine_correct p.poly quadrant l.1 l.2) ih using 2
    simp only [covered,List.mem_cons,exists_eq_or_imp]
    tauto

theorem dominated {X : Type*} {f : X → ℚ} {D E : X → Prop} {a : Answer X}
    (h : Correct f D a) (hs : ∀ x, D x → E x) (hd : ∀ x, E x → ∃ y, D y ∧ f y≤f x) :
    Correct f E a := by
  cases a with
  | empty => exact fun x hx => (hd x hx).elim fun y hy => h y hy.1
  | unbounded => exact fun b => (h b).imp fun y ⟨hy,hb⟩ => ⟨hs y hy,hb⟩
  | minimum w =>
    refine ⟨hs _ h.1,fun x hx => ?_⟩
    obtain ⟨y,hy,hl⟩ := hd x hx
    exact (h.2 _ hy).trans hl

def tilt (p : Data) := -p.b/(2*p.A)
def shift (p : Data) := (-p.c-p.A)/(2*p.A)
def nearest (p : Data) (y : ℤ) : ℤ := ⌈tilt p*y+shift p⌉

theorem nearest_min (p : Data) (hA : 0<p.A) (y x : ℤ) (hx : 0≤x) :
    p.value (max 0 (nearest p y)) y≤p.value x y := by
  let m := nearest p y
  let B := p.b*(y:ℚ)+p.c
  have harg : tilt p*y+shift p=(-B-p.A)/(2*p.A) := by
    unfold tilt shift; dsimp only [B]; ring
  have lo := Int.le_ceil (tilt p*y+shift p)
  have hi := Int.ceil_lt_add_one (tilt p*y+shift p)
  change _≤(m:ℚ) at lo
  change (m:ℚ)<_ at hi
  rw [harg] at lo hi
  have hpos : 0<2*p.A := by positivity
  have hlow := (div_le_iff₀ hpos).mp lo
  have hhigh := (lt_div_iff₀ hpos).mp (show (m:ℚ)-1<(-B-p.A)/(2*p.A) by linarith only [hi])
  have diff (k : ℤ) : p.value x y-p.value k y=((x:ℚ)-k)*(p.A*(x+k)+B) := by
    simp only [Data.value,B]; ring
  change p.value (max 0 m) y ≤ p.value x y
  by_cases hm : m≤0
  · rw [max_eq_left hm]
    by_cases hz : x=0
    · simp [hz]
    · have hxi : (1:ℚ)≤x := by exact_mod_cast (show (1:ℤ)≤x by omega)
      have hmi : (m:ℚ)≤0 := by exact_mod_cast hm
      apply sub_nonneg.mp; rw [diff]
      apply mul_nonneg (by simp; exact_mod_cast hx)
      simp only [Int.cast_zero,add_zero]
      nlinarith only [hlow,mul_nonpos_of_nonneg_of_nonpos hA.le hmi,
        mul_le_mul_of_nonneg_left hxi hA.le]
  · rw [max_eq_right (by omega : 0≤m)]
    rcases lt_trichotomy x m with hl|rfl|hg
    · have hxi : (x:ℚ)≤m-1 := by exact_mod_cast (show x≤m-1 by omega)
      apply sub_nonneg.mp; rw [diff]
      apply mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast sub_nonpos.mpr hl.le)
      nlinarith only [hhigh,mul_le_mul_of_nonneg_left hxi hA.le]
    · exact le_rfl
    · have hxi : (m:ℚ)+1≤x := by exact_mod_cast (show m+1≤x by omega)
      apply sub_nonneg.mp; rw [diff]
      apply mul_nonneg (by exact_mod_cast sub_nonneg.mpr hg.le)
      nlinarith only [hlow,mul_le_mul_of_nonneg_left hxi hA.le]

def axisLine : LineData := (![0,0],![0,1])
def residueLine (p : Data) (r : ℕ) : LineData :=
  (![nearest p r,(r:ℤ)],![(tilt p).num,((tilt p).den:ℤ)])

def lines (p : Data) : List LineData :=
  axisLine :: (List.range (tilt p).den).map (residueLine p)

theorem nearest_period (p : Data) (r : ℕ) (k : ℤ) :
    nearest p ((r:ℤ)+k*(tilt p).den)=nearest p r+k*(tilt p).num := by
  have hn := (div_eq_iff (by exact_mod_cast (tilt p).den_nz : ((tilt p).den:ℚ)≠0)).mp (tilt p).num_div_den
  have he : tilt p*((r:ℚ)+(k:ℚ)*(tilt p).den)+shift p = (tilt p*r+shift p)+((k*(tilt p).num:ℤ):ℚ) := by
    rw [Int.cast_mul,hn]; ring
  simp only [nearest,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [he,Int.ceil_add_intCast]

theorem on_axis (y : ℤ) : line axisLine.1 axisLine.2 y=![0,y] := by
  funext i; fin_cases i <;> simp [line,axisLine]

theorem on_residue (p : Data) (y : ℤ) :
    ∃ l∈lines p, ∃ t, line l.1 l.2 t=![nearest p y,y] := by
  let D : ℤ := (tilt p).den
  have hD : 0<D := by dsimp [D]; exact_mod_cast (tilt p).den_pos
  let r := (y%D).toNat
  let k := y/D
  have hr : (r:ℤ)=y%D := Int.toNat_of_nonneg (Int.emod_nonneg _ hD.ne')
  have he : (r:ℤ)+k*D=y := by rw [hr]; exact Int.emod_add_ediv' _ _
  have hlt : r<(tilt p).den := by have := Int.emod_lt_of_pos y hD; dsimp [D] at hr this; omega
  refine ⟨residueLine p r,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hlt,rfl⟩),k,?_⟩
  have hp := nearest_period p r k
  change nearest p ((r:ℤ)+k*D)=_ at hp
  rw [he] at hp
  funext i; fin_cases i
  · simpa [line,residueLine] using hp.symm
  · simpa [line,residueLine,D] using he

theorem positive_case (p : Data) (ha : 0<p.A) :
    Correct (evaluate p.poly) (fun x => inPoly quadrant (rational x)) (minimizeLines p (lines p)) := by
  apply dominated (minimizeLines_spec p _) (fun _ h => h.1)
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := (quadrant_spec _).1 hx
  let m := max 0 (nearest p (x 1))
  let z : Point 2 := ![m,x 1]
  refine ⟨z,⟨(quadrant_spec _).2 ⟨le_max_left _ _,hx₁⟩,?_⟩,?_⟩
  · by_cases h : nearest p (x 1)≤0
    · exact ⟨axisLine,List.mem_cons_self, x 1,by simpa only [z,m,max_eq_left h] using on_axis (x 1)⟩
    · simpa only [z,m,max_eq_right (by omega : 0≤nearest p (x 1))] using on_residue p (x 1)
  · simp only [poly_eval]; exact nearest_min p ha _ _ hx₀

theorem negative_square (p : Data) (ha : p.A<0) :
    Correct (evaluate p.poly) (fun x => inPoly quadrant (rational x)) .unbounded := by
  intro B
  let g : RatCubic := ⟨0,p.A,p.c,p.tail.eval 0⟩
  have h : g.clear.neg.Positive := by
    apply Or.inr; apply Or.inl
    refine ⟨by simp [g,RatCubic.clear,Cubic.neg],?_⟩
    have hnum := BinaryCoerciveMinimum.num_sign _ ha
    have hc : (0:ℤ)<p.c.den := by exact_mod_cast p.c.den_pos
    have hd : (0:ℤ)<(p.tail.eval 0).den := by exact_mod_cast (p.tail.eval 0).den_pos
    change 0 < -(p.A.num*((0:ℚ).den:ℤ)*p.c.den*(p.tail.eval 0).den)
    simp only [Rat.den_zero,Nat.cast_one,mul_one,neg_pos]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum hc) hd
  obtain ⟨k,hk⟩ := BinaryCoerciveMinimum.descending g h B
  refine ⟨![(k:ℤ),0],(quadrant_spec _).2 ⟨by change 0≤(k:ℤ); exact_mod_cast k.zero_le,le_rfl⟩,?_⟩
  rw [poly_eval]
  change p.value k 0 < B
  convert hk using 1; simp [g,Data.value,RatCubic.eval]; ring

theorem negative_slope (p : Data) (ha : p.A=0) (hneg : p.b<0 ∨ p.c<0) :
    Correct (evaluate p.poly) (fun x => inPoly quadrant (rational x)) .unbounded := by
  have hY : ∃ y : ℕ, p.b*y+p.c<0 := by
    rcases hneg with h|h
    · obtain ⟨y,hy⟩ := exists_nat_gt (p.c/(-p.b))
      exact ⟨y,by have ht := (div_lt_iff₀ (neg_pos.mpr h)).mp hy; linarith⟩
    · exact ⟨0,by simpa using h⟩
  obtain ⟨y,hy⟩ := hY
  intro B
  obtain ⟨x,hx⟩ := exists_nat_gt ((p.tail.eval y-B)/(-(p.b*y+p.c)))
  have ht := (div_lt_iff₀ (neg_pos.mpr hy)).mp hx
  refine ⟨![(x:ℤ),(y:ℤ)],(quadrant_spec _).2 ⟨by change 0≤(x:ℤ); exact_mod_cast x.zero_le,by change 0≤(y:ℤ); exact_mod_cast y.zero_le⟩,?_⟩
  rw [poly_eval]
  change p.value x y<B
  simp only [Data.value,ha,zero_mul,zero_add,Int.cast_natCast]
  linarith

theorem axis_case (p : Data) (ha : p.A=0) (hb : 0≤p.b) (hc : 0≤p.c) :
    Correct (evaluate p.poly) (fun x => inPoly quadrant (rational x)) (minimizeLines p [axisLine]) := by
  apply dominated (minimizeLines_spec p _) (fun _ h => h.1)
  intro z hz
  obtain ⟨hx,hy⟩ := (quadrant_spec _).1 hz
  refine ⟨![0,z 1],⟨(quadrant_spec _).2 ⟨le_rfl,hy⟩,axisLine,List.mem_singleton_self _,z 1,on_axis _⟩,?_⟩
  rw [poly_eval,poly_eval]
  change p.value 0 (z 1)≤p.value (z 0) (z 1)
  simp only [Data.value,ha,zero_mul,zero_add,Int.cast_zero,mul_zero,zero_add,le_add_iff_nonneg_left]
  exact mul_nonneg (add_nonneg (mul_nonneg hb (by exact_mod_cast hy)) hc) (by exact_mod_cast hx)

def solve (p : Data) : Answer (Point 2) :=
  if 0<p.A then minimizeLines p (lines p)
  else if p.A<0 ∨ p.b<0 ∨ p.c<0 then .unbounded else minimizeLines p [axisLine]

theorem solve_correct (p : Data) :
    Correct (evaluate p.poly) (fun z => 0≤z 0 ∧ 0≤z 1) (solve p) := by
  have h : Correct (evaluate p.poly) (fun z => inPoly quadrant (rational z)) (solve p) := by
    unfold solve
    split <;> rename_i hpos
    · exact positive_case p hpos
    · split <;> rename_i hneg
      · rcases hneg with ha|hl
        · exact negative_square p ha
        · by_cases ha : p.A<0
          · exact negative_square p ha
          · exact negative_slope p (by linarith) hl
      · push_neg at hneg
        exact axis_case p (by linarith [hneg.1]) hneg.2.1 hneg.2.2
  simpa only [quadrant_spec] using h

end BinaryQuadraticMinimum
