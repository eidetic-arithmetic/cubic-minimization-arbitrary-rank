import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite certificates and algebraic steps for Norm Faces and Nonic Nodes.
The algorithmic and geometric comparison theorems are proved in the manuscript. -/
namespace NormFaceOrbitChecks

theorem cubeDifference (s x y : ℝ) :
    2 * (s^3 + x^3 + y^3 - 3*s*x*y) =
      (s+x+y)*((s-x)^2 + (x-y)^2 + (y-s)^2) := by ring

theorem gridKernel {F : Type*} [Field F] (a b h x z y w v : F)
    (ha : a ≠ 0) (hx : x=a*h) (hz : z=a*x) (hy : y=b*h)
    (hv : v=b*y) (hw : a*w=b*z) :
    x=a*h ∧ z=a^2*h ∧ y=b*h ∧ w=a*b*h ∧ v=b^2*h := by
  refine ⟨hx, ?_, hy, ?_, ?_⟩
  · rw [hz, hx]; ring
  · apply mul_left_cancel₀ ha
    rw [hw, hz, hx]; ring
  · rw [hv, hy]; ring

theorem normSqueeze (t T κ c p v2 : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v2)
    (hpBound : t*p ≤ 2*c) (hvBound : v2 ≤ 4*κ*T*c) :
    t*(p*v2) ≤ 8*κ*c^2*T := by
  calc t*(p*v2) = (t*p)*v2 := by ring
       _ ≤ (2*c)*v2 := mul_le_mul_of_nonneg_right hpBound hv
       _ ≤ (2*c)*(4*κ*T*c) := mul_le_mul_of_nonneg_left hvBound (by positivity)
       _ = _ := by ring

theorem tensorAlternation {F I : Type*} [Field F] [CharZero F]
    (a : I → I → I → F)
    (sy : ∀ i j k, a i j k = a j i k)
    (sk : ∀ i j k, a i j k = -a i k j) (i j k : I) :
    a i j k = 0 := by
  linear_combination (1/2:F)*(sy i j k) + (1/2:F)*(sk j i k) -
    (1/2:F)*(sy j k i) - (1/2:F)*(sk k j i) + (1/2:F)*(sy k i j) +
    (1/2:F)*(sk i k j)

theorem involutionKernel {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (N : V →ₗ[K] V)
    (sq : ∀ v, N (N v) = 0) (dim : Module.finrank K V = 4) :
    2 ≤ Module.finrank K (LinearMap.ker N) := by
  have incl : LinearMap.range N ≤ LinearMap.ker N := by
    rintro x ⟨v, rfl⟩
    exact sq v
  have le := Submodule.finrank_mono incl
  have dims := LinearMap.finrank_range_add_finrank_ker N
  omega

theorem frobeniusInversion :
    2^5 % 11 = 10 ∧ 2^6 % 13 = 12 ∧
    2^4 % 17 = 16 ∧ 2^9 % 19 = 18 := by decide

private def reps : List (List Nat) :=
  [[0,1,2,3,4,5], [0,1,2,3,4,6], [0,1,2,3,4,7],
   [0,1,2,3,5,6], [0,1,2,3,5,9], [0,1,2,4,5,7]]

private def smallSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs =>
    (smallSubsets k xs).map (x :: ·) ++ smallSubsets (k+1) xs

private def mask (xs : List Nat) : Nat :=
  xs.foldl (fun m i => m ||| (1 <<< i)) 0

private def transformMasks (A : List Nat) : List Nat := do
  let k ← List.range 10
  let v ← List.range 11
  return mask (A.map (fun j => ((k+1)*j+v)%11))

private def catalog : Nat :=
  (reps.flatMap transformMasks).foldl (fun s i => s ||| (1 <<< i)) 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem elevenOrbitCoverage :
    (smallSubsets 6 (List.range 11)).length = 462 ∧
    (smallSubsets 6 (List.range 11)).all (fun a => catalog.testBit (mask a)) = true := by
  decide

private def triples : List (List Nat) := do
  let i ← List.range 6
  let j ← List.range 6
  let k ← List.range 6
  if i ≤ j ∧ j ≤ k then return [i,j,k] else failure

private def weight (A term : List Nat) : Nat :=
  (term.map (fun i => A[i]!)).sum

/-- Exact integer elimination. At pivot e, the row replacement is
e * row - first_entry * pivot_row, invertible over the rationals. -/
private def rankZ : Nat → List (List Int) → Nat
  | 0, _ => 0
  | fuel+1, rows =>
    match rows.find? (fun r => r.headD 0 != 0) with
    | none => rankZ fuel (rows.map List.tail)
    | some pivot =>
      let e := pivot.headD 0
      let lower := (rows.erase pivot).map fun row =>
        (row.tail.zip pivot.tail).map fun (a,b) => e*a-(row.headD 0)*b
      1 + rankZ fuel lower

private def nullity (terms : List (List Nat)) : Nat :=
  let rows := (List.range 6).map fun i =>
    terms.map fun t => Int.ofNat (t.count i)
  terms.length - rankZ terms.length rows

private def residues (A : List Nat) : List Nat :=
  (List.range 11).map fun s =>
    nullity (triples.filter fun t => weight A t % 11 == s)

private def homogeneousBlocks (A : List Nat) : Bool :=
  (List.range 11).all fun s =>
    let group := triples.filter fun t => weight A t % 11 == s
    nullity group == nullity (group.filter fun t => weight A t == s)

theorem elevenStationarity :
    reps.map residues =
      [[0,0,0,0,0,0,1,1,1,1,0], [0,0,0,0,0,0,1,0,1,0,0],
       [0,0,0,0,0,0,1,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0],
       [0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0]] ∧
    reps.all homogeneousBlocks = true := by decide


/-- Digits in base p represent low-to-high coefficients of a polynomial. -/
private def digit (p a i : Nat) : Nat := a / p^i % p
private def digits (p n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + (f i % p)*p^i) 0
private def addScale (p n a k b : Nat) : Nat :=
  digits p n fun i => digit p a i + k*digit p b i
private def shiftMod (p n modulus a : Nat) : Nat :=
  let top := digit p a (n-1)
  digits p n fun i =>
    (if i = 0 then 0 else digit p a (i-1)) + p*p - top*digit p modulus i
private def productMod (p n modulus a b : Nat) : Nat :=
  ((List.range n).foldl (fun (state : Nat × Nat) i =>
      (addScale p n state.1 (digit p b i) state.2, shiftMod p n modulus state.2))
    (0,a)).1
private def powerMod (p n modulus exponent : Nat) : Nat :=
  let step := fun (v : Nat × Nat × Nat) =>
    (if v.2.2 % 2 == 1 then productMod p n modulus v.1 v.2.1 else v.1,
     productMod p n modulus v.2.1 v.2.1, v.2.2/2)
  ((List.range 24).foldl (fun v _ => step v) (1,p,exponent)).1
private def rabinBin (p n modulus k inv : Nat) : Bool :=
  let xq := powerMod p n modulus (p^k)
  powerMod p n modulus (p^n) == p &&
    productMod p n modulus (addScale p n xq (p-1) p) inv == 1

theorem finiteFieldFactors :
    7^8 < 2^24 ∧ 5^9 < 2^24 ∧ rabinBin 5 9 629 3 543572 = true ∧
    rabinBin 7 8 10 4 5001696 = true ∧
    (List.range 11).all (fun t => (t*t+10*t+1)%11 != 0) = true := by decide

private def N : Int := 38500001
private def D : Int := 10^35
private def lower : Int := 125992105293697149418276694309712745
private def yn (m : Int) : Int := 2*(N-1)*D^3-(N-2)*m^3
private def polynomialSign (m : Int) : Int :=
  let y := yn m
  N*y^3+(154-3*(N-1))*D^9+115*m*D^8-20*m^2*D^7-105*m^3*D^6
     -119*m*y*D^5+70*m^2*y*D^4+70*y^2*D^3+175*m*y^2*D^2

theorem rootBox :
    0 < polynomialSign lower ∧ polynomialSign (lower+1) < 0 ∧
    1259921052*D < 10^9*lower ∧ 10^9*(lower+1) < 1259921053*D ∧
    1442247037*D^3 < 10^9*yn (lower+1) ∧ 10^9*yn lower < 1442247038*D^3 := by decide

private abbrev Bounds := Int × Int
private def sumB (a b : Bounds) : Bounds := (a.1+b.1,a.2+b.2)
private def minusB (a : Bounds) : Bounds := (-a.2,-a.1)
private def timesB (a b : Bounds) : Bounds :=
  let u := a.1*b.1
  let v := a.1*b.2
  let w := a.2*b.1
  let z := a.2*b.2
  (min (min u v) (min w z),max (max u v) (max w z))
private def tensorNumerators : List Int := [231230573112569184, -318779149920, 27719926080, -1848005544, 164933560176, -97019741280, 27720243480, -106721880805211124, 164933556036, -194039811000, -242549160000, -79695287730, -97019740920, 1501695051, 121058, -97019741241, -485098704258, -160082577269990172, 360682, 106259999610, -693000018, 35573960268330108, -79695278130, 97019413200, -1501251531, 328342, 27720100080, 3003060822, 82467230538, -48510259140, 242549548542, 581980, 212519805600, 48509891220, -36960500760, -109956002856, 57807892527260859, 82467297738, -97020350280, -121275437850, -155918, -97020550200, -18479882880, -121275320250, -80041791059713506, 64680001680, 53360859089995044, -106260205830, -692882418, 18479618280, -109955414856, 129360003360, 26680597020296502, 64680736680, 323400008400, 35574001848000024]
private def precision : Int := 10^9
private def physical : Array Bounds :=
  let one := (precision,precision)
  let x := (1259921052,1259921053)
  let y := (1442247037,1442247038)
  #[timesB one one,timesB one x,timesB x x,timesB one y,timesB x y,timesB y y]
private def hessianBound (i j : Nat) : Bounds :=
  (triples.zip tensorNumerators).foldl (fun acc (m,c) =>
    let row := m.erase i
    let k := (row.erase j).headD 0
    let coeff : Int := c*(m.count i : Int)*(row.count j : Int)
    sumB acc (timesB (coeff,coeff) physical[k]!)) (0,0)
private def hessianEntries : Array (Array Bounds) := #[#[(268922365491620877051431087386173188,268922365705065242454435104076339368),(-106721940340151754167066279706552408,-106721940340151089305024628409087688),(1555865469950578748042238886608,1555865471250297603310527235118),(32502345952304487008168003872,32502346531888077501925542962),(-537642878008502505984789647028,-537642876939535486953633652528)],
  #[(-106721940340151754167066279706552408,-106721940340151089305024628409087688),(550585149515928822810832521443233776,550585150389930836701821851591850846),(-46156520906575999952738790416,-46156520172492541544434419436),(-166493833378691016900806029159834704,-166493833147809620984365388958633954),(-145445535524645580746336733702396544,-145445535308358155760117165865732504)],
  #[(1555865469950578748042238886608,1555865471250297603310527235118),(-46156520906575999952738790416,-46156520172492541544434419436),(461757273575470218811470493094078252,461757273895636436714428938678009132),(-1107171833991068038170859694424,-1107171833117034764757141174824),(-160082002489902206200847104372234224,-160082002489900902334549877484242784)],
  #[(32502345952304487008168003872,32502346531888077501925542962),(-166493833378691016900806029159834704,-166493833147809620984365388958633954),(-1107171833991068038170859694424,-1107171833117034764757141174824),(290890722783260126367296613321816428,290890723215833992020401320388538008),(-127056942387564210794531419809290514,-127056942185869173359475583875777984)],
  #[(-537642878008502505984789647028,-537642876939535486953633652528),(-145445535524645580746336733702396544,-145445535308358155760117165865732504),(-160082002489902206200847104372234224,-160082002489900902334549877484242784),(-127056942387564210794531419809290514,-127056942185869173359475583875777984),(443981350226660542700242418060677776,443981350842341080388974746921209376)]]
theorem hessianCertificate :
    ((List.range 5).map (fun i =>
      ((List.range 5).map (fun j => hessianBound (i+1) (j+1))).toArray)).toArray
      = hessianEntries := by decide

private def detB : List Nat → List Nat → Bounds
  | [],_ => (1,1)
  | i::is,js =>
    (js.zipIdx.foldl (fun acc (j,k) =>
      let row := hessianEntries[i]!
      let v := timesB row[j]! (detB is (js.eraseIdx k))
      sumB acc (if k%2 == 0 then v else minusB v)) (0,0))
private def hessianUnit : Int := 17787000924000012*precision^2
private def positiveDetBounds (k : Nat) (lo hi : Int) : Bool :=
  let v := detB (List.range k) (List.range k)
  lo*hessianUnit^k < v.1 && v.2 < hi*hessianUnit^k

theorem symmetricPencilMinors :
    positiveDetBounds 1 14 16 = true ∧ positiveDetBounds 2 431 433 = true ∧
    positiveDetBounds 3 11000 11500 = true ∧ positiveDetBounds 4 148000 150000 = true ∧
    positiveDetBounds 5 1800000 1900000 = true := by decide

end NormFaceOrbitChecks
