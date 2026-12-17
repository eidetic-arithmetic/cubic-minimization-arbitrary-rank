import CubicBinaryThresholdBudget
set_option exponentiation.threshold 512
namespace CubicRankFourBinaryVerifier
open CubicPolyhedra RationalProjection OneRecessionDirection CubicRawWitnessBudget CubicRawNormResidual
open CubicBitThreshold CubicRawBitInput CubicNormChainPacket CubicBinaryNormSlice CubicNormChainBudget
open CubicBalancedGenerators CubicSignedNormThreshold CubicBinaryThresholdBudget CubicSignedGates CubicRationalBitChecks
variable {n : ℕ}

def atWidth (L i : ℕ) := max (max L 2) i
abbrev Family (P : List (Inequality n)) (w : ℕ) :=
  (Positions n (P.map (CubicRawBitInput.row w)).length → Block w) × Packet (steps w) (B w)
abbrev Certificate (P : List (Inequality n)) (L : ℕ) :=
  (Fin n → Block (CubicBinaryThresholdBudget.width L)) ⊕
  (i : Fin (CubicBinaryThresholdBudget.width L+1)) × Family P (atWidth L i)

def pointRun (P : List (Inequality n)) (f : Objective n) (t : ℚ) (w : ℕ) (x : Fin n → Block w) :=
  verifier (fun i => read (x i)) (P.map (CubicRawBitInput.row w)) (polynomial w f) (field w t)

theorem point_spec (P : List (Inequality n)) (f : Objective n) (t : ℚ) (w : ℕ) (hw : inputBits P f t≤w) (x : Fin n → Block w) :
    ((pointRun P f t w x).1=true ↔ inPoly P (rational (point (fun i => read (x i)))) ∧ evaluate f (point (fun i => read (x i)))≤t) ∧
    (pointRun P f t w x).2≤(P.length+1)*localBudget (max (f.length+1) (n+1)) w := by
  obtain ⟨hf,hr,ht⟩ := fields P f t w hw
  have m : (P.map (CubicRawBitInput.row w)).map inequality=P := by
    rw [List.map_map]; exact (List.map_congr_left (fun r h => (row_spec w r (hr _ h)).1)).trans (List.map_id _)
  have h := threshold (fun i => read (x i)) (P.map (CubicRawBitInput.row w)) (polynomial w f) (field w t) w
    (fun i => (width_read _).le) (by intro r h; obtain ⟨r,hr',rfl⟩ := List.mem_map.mp h; exact (row_spec w _ (hr _ hr')).2)
    (by intro term mem; unfold polynomial at mem; obtain ⟨a,ha,e⟩ := List.mem_map.mp mem; subst term; exact (field_spec w _ (hf _ ha)).2) (field_spec w t ht).2
  rw [polynomial_spec f w hf] at h
  simpa only [pointRun,m,(field_spec w t ht).1,List.length_map,polynomial] using h

def verify (P : List (Inequality n)) (f : Objective n) (t : ℚ) (z : Certificate P (inputBits P f t)) : Bool × ℕ :=
  match z with
  | .inl x => pointRun P f t _ x
  | .inr ⟨_,b,c⟩ => raw P f t _ b c

def size (P : List (Inequality n)) (L : ℕ) (z : Certificate P L) :=
  match z with
  | .inl _ => 1+2*n*CubicBinaryThresholdBudget.width L
  | .inr ⟨i,_,_⟩ => 2+i.val+outerBits n P.length (atWidth L i)

theorem measured (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4)
    (z : Certificate P (inputBits P f t)) :
    ((verify P f t z).1=true → ∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ∧
    (verify P f t z).2≤work (inputBits P f t) ∧ size P (inputBits P f t) z≤storage (inputBits P f t) := by
  let L := inputBits P f t
  let U := CubicBinaryThresholdBudget.width L
  have large : L+2≤U := (width_spec L).1
  have dim : n≤L+4 := by have := dimension P f t; dsimp only [L]; omega
  have rows : P.length≤L := by dsimp [L,inputBits]; omega
  have ts : f.length≤L := by dsimp [L,inputBits]; omega
  cases z with
  | inl x =>
    obtain ⟨spec,cost⟩ := point_spec P f t U (by omega) x
    refine ⟨fun ok => ⟨_,spec.mp ok⟩,?_,?_⟩
    · have q := Nat.mul_le_mul (show P.length+1≤L+6 by omega) (CubicBitThreshold.mono _ _ U (show max (f.length+1) (n+1)≤L+6 by omega))
      exact cost.trans (q.trans (by dsimp only [work,U,L] at *; omega))
    · have cap := Nat.mul_le_mul_right U (Nat.mul_le_mul_left 2 dim)
      change 1+2*n*U≤storage L; dsimp only [storage,U,L] at *; omega
  | inr z =>
    obtain ⟨i,b,c⟩ := z
    have iw : i.val≤U := Nat.le_of_lt_succ i.isLt
    have v : atWidth L i≤U := by unfold atWidth; omega
    have hh := raw_spec P f t (atWidth L i) (by unfold atWidth; omega) (by unfold atWidth; omega) b c
    have m := norm_mono dim rows ts v
    refine ⟨hh.1,hh.2.trans (m.1.trans ?_),?_⟩
    · dsimp only [work,U,L] at *; omega
    · change 2+i.val+outerBits n P.length (atWidth L i)≤storage L
      dsimp only [storage,U,L] at *; omega

theorem complete (P : List (Inequality n)) (f : Objective n) (t : ℚ) (r : rank P≤4) :
    (∃ x : Point n,inPoly P (rational x) ∧ evaluate f x≤t) ↔
    ∃ z : Certificate P (inputBits P f t),(verify P f t z).1=true := by
  let L := inputBits P f t
  let U := CubicBinaryThresholdBudget.width L
  have h := width_spec L
  have large : L≤U := by dsimp only [U]; omega
  have pointPass (x : Point n) (sz : ∀ i,(x i).natAbs<2^U) (ok : inPoly P (rational x) ∧ evaluate f x≤t) :
      ∃ z : Certificate P L,(verify P f t z).1=true := by
    exact ⟨.inl (fun i => block U (x i)),(gates P f t x U r large sz).1.mpr ok⟩
  constructor
  · intro yes
    rcases (CubicRankFourShortWitness.complete P f t r).mp yes with ⟨x,sz,run,_⟩|⟨w,bound,⟨x,sz,run,_⟩|⟨big,two,b,c,ok,_⟩⟩
    · have short := CubicRawEssentialThreshold.polynomial_width P f t r
      have big : L≤CubicRawEssentialThreshold.width P f t := by
        unfold CubicRawEssentialThreshold.width CubicEssentialCellDescent.cap
        have pos : 0<CubicEssentialCellDescent.coefficient^5 := pow_pos (by unfold CubicEssentialCellDescent.coefficient; omega) _
        exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ pos))
      exact pointPass x (fun i => (sz i).trans_le (Nat.pow_le_pow_right (by decide) (short.trans h.2.1)))
        ((gates P f t x _ r big sz).1.mp run)
    · change w≤packetCap L at bound
      have ww : pointWidth L w≤U := (by unfold pointWidth; omega : pointWidth L w≤pointWidth L (packetCap L)).trans h.2.2.1
      have small i := Nat.size_le.mp (sz i)
      exact pointPass x (fun i => (small i).trans_le (Nat.pow_le_pow_right (by decide) ww))
        ((gates P f t x _ r (by unfold pointWidth; omega) small).1.mp run)
    · let i : Fin (U+1) := ⟨w,Nat.lt_succ_of_le (bound.trans h.2.2.2)⟩
      have e : atWidth L i=w := max_eq_right (max_le big two)
      have lift (v) (eq : v=w) : ∃ b' : Family P v,(raw P f t v b'.1 b'.2).1=true := by subst v; exact ⟨⟨b,c⟩,ok⟩
      obtain ⟨p,pass⟩ := lift _ e
      exact ⟨.inr ⟨i,p⟩,pass⟩
  · rintro ⟨z,h⟩; exact (measured P f t r z).1 h
end CubicRankFourBinaryVerifier
