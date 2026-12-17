import CubicNormChainCircuit
import CubicNormDecision

namespace CubicNormChainBudget
open CubicNormChainCircuit CubicSignedGates CubicGateArithmetic CubicGateFormulas CubicNormGates
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicDenseEncoding
open CubicIdealHeights CubicShortCertificates CubicNormCompleteness CubicBalancedGenerators
open CubicOrderBalance CubicOrderUnitBound CubicNormNormalization CubicBalancedHeights
open scoped Matrix
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def B (S : ℕ) := fieldWidth S+2*(3*S+3)+4
def witnessBits (S : ℕ) := 2*B S*(19+34*steps S)
def gateBudget (S : ℕ) := (steps S+2)*(constantWork*(B S+1)^2)

theorem sizes (S : ℕ) : B S=1329*S+7195 ∧ steps S=108*S+288 := by
  unfold B fieldWidth transportWidth CubicBalancedGenerators.width steps; omega

private theorem quotient (a m : ℤ) : |a/m|≤|a| := by
  simpa only [Int.natCast_natAbs] using
    (Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs a m))

private theorem quadratic_bound (v : Fin 6 → ℤ) (x : Vec) (C H : ℤ)
    (c : ∀ i,|v i|≤C) (h : Small H x) :
    |(form quadratics v).val x|≤6*(C*H*H) := by
  have nn : 0≤C := (abs_nonneg _).trans (c 0)
  have hn : 0≤H := (abs_nonneg _).trans (h 0)
  have term (i j k) : |v i*x j*x k|≤C*H*H := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (c i) (h j) (abs_nonneg _) nn) (h k) (abs_nonneg _) (mul_nonneg nn hn)
  rw [CubicDenseHeights.quadratic_eval]
  simp only [pow_one,pow_two,←mul_assoc]
  calc
    _ ≤ |v 0*x 0*x 0|+|v 1*x 0*x 1|+|v 2*x 0*x 2|+|v 3*x 1*x 1|+|v 4*x 1*x 2|+|v 5*x 2*x 2| := by
      repeat
        first | exact le_rfl | apply (abs_add_le _ _).trans; apply add_le_add_right
    _ ≤ _ := by linarith only [term 0 0 0,term 1 0 1,term 2 0 2,term 3 1 1,term 4 1 2,term 5 2 2]

private theorem narrow {x : ℤ} {K W : ℕ} (h : |x|≤(2:ℤ)^K) (hk : K<W) : x.natAbs<2^W := by
  have hh : x.natAbs≤2^K := by exact_mod_cast (show (x.natAbs:ℤ)≤(2:ℤ)^K by simpa using h)
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) hk)

private theorem rem_bounds (S : ℕ) (m : ℤ) (md : m≠0) (hm : |m|≤(2:ℤ)^(3*S+3))
    (ss : List DenseStep) (here : Vec) (hr : Small |m| here)
    (co : ∀ s∈ss,∀ i,|s.cubic i|≤(2:ℤ)^fieldWidth S)
    (qu : ∀ s∈ss,∀ i j,|s.quadratic i j|≤(2:ℤ)^fieldWidth S) :
    ∀ s∈augment m here ss,s.All (fun z => z.natAbs<2^B S) := by
  induction ss generalizing here with
  | nil => simp [augment]
  | cons s ss ih =>
    let x := applyMap (fun i => form quadratics (s.quadratic i)) here
    have red := CubicShortChain.reduce_small m md x
    have cur (i) := quadratic_bound (s.quadratic i) here _ _ (qu s List.mem_cons_self i)
      (show Small ((2:ℤ)^(3*S+3)) here from fun i => (hr i).trans hm)
    have qcap (i) : |x i/m|≤(2:ℤ)^(fieldWidth S+2*(3*S+3)+3) := by
      have cc := (quotient (x i) m).trans (cur i)
      rw [pow_add,pow_add,pow_mul',pow_two]; norm_num
      nlinarith only [cc,show 0≤(2:ℤ)^fieldWidth S*(2:ℤ)^(3*S+3)*(2:ℤ)^(3*S+3) by positivity]
    simp only [augment,List.forall_mem_cons]
    refine ⟨⟨fun i => narrow (co _ List.mem_cons_self _) (by unfold B; omega),
      fun i j => narrow (qu _ List.mem_cons_self _ _) (by unfold B; omega),
      fun i => narrow ((red i).trans hm) (by unfold B; omega),fun i => narrow (qcap i) (by unfold B; omega)⟩,?_⟩
    exact ih _ red (fun t ht => co t (List.mem_cons_of_mem _ ht)) (fun t ht => qu t (List.mem_cons_of_mem _ ht))

def header (a b c : ℤ) (A : Mat) (off : Vec) (T : ℤ) (d : Dense) : env
  | .a => a | .b => b | .c => c | .matrix i j => A i j | .offset i => off i | .ceiling => T
  | .claimed => d.value | .output i j => d.output i j | .lift i => d.residueLift i | _ => 0

private theorem aug_length (m : ℤ) (here : Vec) (ss : List DenseStep) :
    (augment m here ss).length=ss.length := by
  induction ss generalizing here with
  | nil => rfl
  | cons s t ih => simp [augment,ih]

/-- Any positive soluble norm coset in the input range admits an accepted
binary chain. The data here include the residues and Euclidean quotients. -/
theorem short_binary {a b c : ℤ} {θ u v : ℝ} (σ : Signature a b c θ u v)
    (A : Mat) (off y : Vec) (md : A.det≠0) (S : ℕ)
    (ha : |a|≤(2:ℤ)^S) (hb : |b|≤(2:ℤ)^S) (hc : |c|≤(2:ℤ)^S)
    (hA : SmallMat ((2:ℤ)^S) A) (ho : Small ((2:ℤ)^S) off)
    (T : ℤ) (np : 0<(orderNorm a b c).val (off+A.mulVec y))
    (nh : (orderNorm a b c).val (off+A.mulVec y)≤T) (ht : T≤(2:ℤ)^S) :
    ∃ (d : Dense) (r q : Vec) (ss : List (Stage ℤ)),
      let p := header a b c A off T d
      let e := CubicSignedGates.encode (B S)
      let out := CubicNormChainCircuit.binary (e ∘ p) (e ∘ r) (e ∘ q) (ss.map (Stage.map e))
      d.value=(orderNorm a b c).val (off+A.mulVec y) ∧ ss.length=steps S ∧
      (∀ j∈jobs p r q ss,∀ i,(j.2 i).natAbs<2^B S) ∧ out.1=true ∧ out.2≤gateBudget S := by
  obtain ⟨d,len,fit,value,ok⟩ := short σ A off y md S ha hb hc hA ho T np nh ht
  let p := header a b c A off T d
  let r := reduce A.det seed
  let q := fun i => seed i/A.det
  let ss := augment A.det r d.steps
  have m : |A.det|≤(2:ℤ)^(3*S+3) := by
    simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using
      (Int.ofNat_le.mpr (CubicNormWork.modulus A hA))
  have fw : S< B S := by unfold B; omega
  have ff : fieldWidth S<B S := by unfold B; omega
  have hT : |T|≤(2:ℤ)^S := by rwa [abs_of_nonneg (np.le.trans nh)]
  have cap : ∀ i,(p i).natAbs<2^B S := by
    intro i
    cases i with
    | a => exact narrow ha fw
    | b => exact narrow hb fw
    | c => exact narrow hc fw
    | ceiling => exact narrow hT fw
    | claimed => exact narrow fit.2.2.2.1 ff
    | matrix i j => exact narrow (hA i j) fw
    | offset i => exact narrow (ho i) fw
    | output i j => exact narrow (fit.2.2.1 i j) ff
    | lift i => exact narrow (fit.2.2.2.2 i) ff
    | coeff _ | old _ | quad _ _ | here _ | after _ | quotient _ => exact Nat.two_pow_pos _
  have rs := CubicShortChain.reduce_small A.det md seed
  have rcap (i) := narrow ((rs i).trans m) (show 3*S+3<B S by unfold B; omega)
  have qs (i : Fin 3) : |seed i|≤1 := by fin_cases i <;> decide
  have qcap (i) := narrow (show |seed i/A.det|≤(2:ℤ)^0 from (quotient (seed i) A.det).trans (qs i)) (show 0<B S by unfold B; omega)
  have all : ∀ s∈ss,s.All (fun z => z.natAbs<2^B S) := by
    apply rem_bounds S A.det md m d.steps r rs
    · intro s hs; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs; exact fit.1 j
    · intro s hs; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs; exact fit.2.1 j
  have bounds := bounded_jobs _ p r q ss cap rcap qcap all
  have sound := encoded p r q ss (B S) bounds
  have pass : accepted (jobs p r q ss) := complete p md d rfl rfl rfl ok
  have size : ss.length=steps S := (aug_length ..).trans len
  exact ⟨d,r,q,ss,value,size,bounds,sound.1.mpr pass,by simpa only [gateBudget,size] using sound.2⟩

end CubicNormChainBudget
