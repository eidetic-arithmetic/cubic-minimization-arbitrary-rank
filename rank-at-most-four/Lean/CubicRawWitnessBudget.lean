import CubicSmallFeasibleCells
import CubicRawBitInput

namespace CubicRawWitnessBudget
open CubicPolyhedra RationalProjection CubicSmallFeasibleCells CubicMinorVertices
open CubicRawBitInput CubicBitThreshold CubicSignedGates CubicRationalBitChecks
open OneRecessionDirection IntegerMonoidCover
variable {n : ℕ}

def ratBits (q : ℚ) := q.num.natAbs.size+q.den.size

/-- A lower bound on the input length, charging the dense rational rows, terms,
and threshold. Tags, signs, indices, and delimiters can only increase it. -/
def inputBits (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  A.length+f.length+rowBudget A+(f.map fun term => ratBits term.1).sum+ratBits t+1

private theorem member_le {α} (l : List α) (w : α → ℕ) (a : α) (h : a∈l) :
    w a≤(l.map w).sum := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h <;> simp only [List.map_cons,List.sum_cons]
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem fits_of (q : ℚ) (B : ℕ) (h : ratBits q≤B) : fits B q := by
  unfold ratBits at h
  exact ⟨Nat.size_le.mp (by omega),Nat.size_le.mp (by omega)⟩

theorem fields (A : List (Inequality n)) (f : Objective n) (t : ℚ) (B : ℕ)
    (big : inputBits A f t≤B) :
    (∀ s∈f,fits B s.1) ∧ (∀ r∈A,rowFits B r) ∧ fits B t := by
  unfold inputBits at big
  refine ⟨fun s hs => fits_of _ _ ?_,fun r hr => ?_,fits_of _ _ (by omega)⟩
  · have := member_le f (fun term => ratBits term.1) s hs
    dsimp only at this; omega
  · have row := member_le A (fun r => payload (packed r)) r hr
    change payload (packed r)≤rowBudget A at row
    have val (i : Fin (n+1)) : ratBits ((packed r) i)≤B := by
      have s := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ratBits (packed r i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change ratBits (packed r i)≤payload (packed r) at s; omega
    constructor
    · apply fits_of; simpa [ratBits,packed] using val 0
    · intro i; apply fits_of; simpa [packed] using val i.succ

theorem dimension (A : List (Inequality n)) (f : Objective n) (t : ℚ) :
    n ≤ inputBits A f t+rank A := by
  cases A with
  | nil =>
    have full : realRecession ([] : List (Inequality n))=Set.univ := by ext; simp [realRecession]
    rw [rank, full, Submodule.span_univ, finrank_top, Module.finrank_pi]; simp
  | cons r rs =>
    have each (i : Fin (n+1)) : 1≤ratBits (packed r i) := by
      have := Nat.size_pos.mpr (packed r i).den_pos
      unfold ratBits; omega
    have many := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at many
    change n+1≤payload (packed r) at many
    simp only [inputBits,rowBudget,List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- A common fixed field width for the original data and for any short chart. -/
def widthFor (A : List (Inequality n)) (f : Objective n) (t : ℚ) :=
  inputBits A f t+(n+1).size+height (n+1) (rowBudget A)+1

theorem value_fits {x : ℤ} (A : List (Inequality n)) (f : Objective n) (t : ℚ)
    (small : |x|≤(n+1:ℕ)*(2:ℤ)^height (n+1) (rowBudget A)) :
    x.natAbs<2^widthFor A f t := by
  rw [←Int.natCast_natAbs] at small
  have sm : x.natAbs≤(n+1)*2^height (n+1) (rowBudget A) := by exact_mod_cast small
  refine sm.trans_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self (n+1)) (Nat.two_pow_pos _)) ?_)
  rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); unfold widthFor; omega

private theorem bit_width_le (k : ℕ) : k.size≤k := Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem width_polynomial (A : List (Inequality n)) (f : Objective n) (t : ℚ) (hr : rank A≤4) :
    widthFor A f t≤3*(inputBits A f t+6)^2 := by
  let L := inputBits A f t
  have dim := dimension A f t
  have d : n+1≤L+6 := by dsimp [L]; omega
  have s := bit_width_le (n+1)
  have sq := Nat.mul_le_mul (s.trans d) d
  have rows : rowBudget A≤L := by dsimp [L,inputBits]; omega
  change L+_+(_*(n+1)+_)+1≤_
  nlinarith only [sq,s,d,rows,Nat.zero_le L]

/-- The actual two binary words per coordinate have this combined length. -/
def witnessBits (w : Fin n → CubicSignedGates.ZWord) :=
  ∑ i, ((w i).1.length+(w i).2.length)

theorem encode_length (x : Point n) (B : ℕ) (hx : ∀ i,(x i).natAbs<2^B) :
    witnessBits (fun i => encode B (x i))=2*n*B := by
  have both (i) : (encode B (x i)).1.length=B ∧ (encode B (x i)).2.length=B :=
    ⟨(binary_spec B _ (by have := hx i; omega)).2,(binary_spec B _ (by have := hx i; omega)).2⟩
  simp [witnessBits,(both _).1,(both _).2,Finset.sum_add_distrib]; ring

/-- Explicit raw arithmetic gate polynomial for every Type A witness, at
any chosen coordinate width B that also fits the input. -/
theorem gates (A : List (Inequality n)) (f : Objective n) (t : ℚ) (x : Point n) (B : ℕ)
    (hr : rank A≤4) (big : inputBits A f t≤B) (hx : ∀ i,(x i).natAbs<2^B) :
    ((run f A x t B).1=true ↔ inPoly A (rational x) ∧ evaluate f x≤t) ∧
    (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B := by
  obtain ⟨hf,hA,ht⟩ := fields A f t B big
  obtain ⟨spec,cost⟩ := ordinary_witness f A x t B hf hA hx ht
  have deg := dimension A f t
  let L := inputBits A f t
  have row : A.length+1≤L+6 := by dsimp [L,inputBits]; omega
  have terms : max (f.length+1) (n+1)≤L+6 := by
    apply max_le
    · dsimp [L,inputBits]; omega
    · dsimp [L]; omega
  exact ⟨spec,cost.trans (Nat.mul_le_mul row (mono _ _ _ terms))⟩

theorem rank_zero (A : List (Inequality n)) (f : Objective n) (t : ℚ) (hr : rank A=0) :
    (∃ x : Point n,inPoly A (rational x) ∧ evaluate f x≤t) ↔
    ∃ x : Point n,let B := widthFor A f t
      (∀ i,(x i).natAbs<2^B) ∧ (run f A x t B).1=true ∧
      witnessBits (fun i => encode B (x i))=2*n*B ∧ B≤3*(inputBits A f t+6)^2 ∧
      (run f A x t B).2≤(inputBits A f t+6)*localBudget (inputBits A f t+6) B := by
  let B := widthFor A f t
  have big : inputBits A f t≤B := by dsimp [B,widthFor]; omega
  have rank4 : rank A≤4 := by omega
  constructor
  · intro yes
    obtain ⟨x,hx,ht,small⟩ := rank_zero_point A f t hr yes
    have fit (i) := value_fits A f t (small i)
    obtain ⟨spec,cost⟩ := gates A f t x B rank4 big fit
    exact ⟨x,fit,spec.mpr ⟨hx,ht⟩,encode_length x B fit,width_polynomial A f t rank4,cost⟩
  · rintro ⟨x,fit,pass,_⟩
    exact ⟨x,(gates A f t x B rank4 big fit).1.mp pass⟩

end CubicRawWitnessBudget
