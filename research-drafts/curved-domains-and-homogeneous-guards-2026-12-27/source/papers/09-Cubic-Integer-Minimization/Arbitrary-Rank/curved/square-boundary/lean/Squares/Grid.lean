import Squares.DigitCost

/-! Decoding the entire grid. Only the w columns, not auxiliary p or Z,
need be exact when the total cost is small. -/
namespace Squares.Digits.System
variable {d D : ℕ} {P : System d D} {z : P.Pt ℤ} {B n : ℤ}

theorem common_bound {E : ℤ} (h : 0 ≤ E) :
    ∃ b : ℤ, 0 ≤ b ∧ b^2 ≤ E ∧ ∀ a : ℤ, a^2 ≤ E → |a| ≤ b := by
  refine ⟨E.toNat.sqrt, by positivity, ?_, ?_⟩
  · have t : E.toNat.sqrt * E.toNat.sqrt ≤ E.toNat := Nat.le_sqrt.mp le_rfl
    rw [sq]
    exact (show (E.toNat.sqrt : ℤ)*E.toNat.sqrt ≤ (E.toNat : ℤ) by exact_mod_cast t).trans_eq
      (Int.toNat_of_nonneg h)
  · intro a ha
    rw [← Int.natCast_natAbs]
    norm_cast
    rw [Nat.le_sqrt]
    have : (↑(a.natAbs * a.natAbs) : ℤ) ≤ (E.toNat : ℤ) := by
      rw [Int.natAbs_mul_self, Int.toNat_of_nonneg h, ← sq]
      exact ha
    exact_mod_cast this

structure Noise (n B : ℤ) (z : P.Pt ℤ) : Prop where
  scale : Scale z.M (base z.f) B
  off : 2*(z.M - table z.f (2*P.J) 0 .one)^2 ≤ z.M
  scaled : ∀ w, 256*(table z.f (P.J-1) 0 (.mon w))^2 ≤ 2*z.M
  plain : ∀ r, |residual n z.f r| ≤ B
  X : ∀ c, |z.f (.inl (c,1)) - z.X*z.f (.inl (c,0))| ≤ B
  M : ∀ c, |z.f (.inl (c,2)) - z.M*z.f (.inl (c,0))| ≤ B

theorem noise (ht : z.X^2 + z.M^2 ≤ z.t) (hm : 1 ≤ z.M) (low : cubic n z ≤ z.M) :
    ∃ B, Noise n B z := by
  obtain ⟨b, hb, hs, bound⟩ := common_bound (energy_nn n ht)
  obtain ⟨he,hc,_⟩ := contributions n ht
  have c (i : Cost d D) : cost z.M z.f i ^ 2 ≤ 2*z.M :=
    (cost_le _ _ i).trans (by linarith only [low,hc])
  refine ⟨b, ⟨⟨hm, hb, ?_, c .xi⟩, ?_, ?_, fun r => bound _ (residual_le n ht r),
    fun t => bound _ (controls n ht t).colX, fun t => bound _ (controls n ht t).colM⟩⟩
  · linarith only [he,low,hs,hm]
  · have := c .off
    rw [cost] at this
    linarith only [this]
  · intro w
    have := c (.scaled w)
    rw [cost] at this
    linarith only [this]

theorem edge (h : Noise n B z) (i : ℕ) (hi : i < P.N) (j : ℕ) (hj : j ≤ P.N)
    (s : Start d D) :
    |(z.M^2+1)*table z.f (i+1) j s - z.X*table z.f i j s| ≤ 5*z.M*B := by
  let r : Fin P.N := ⟨i,hi⟩
  let l : Fin (P.N+1) := ⟨j,by omega⟩
  have he : P.cell i j s = .grid r.castSucc l s := by
    have a : idx P.N i = r.castSucc := Fin.ext (min_eq_left hi.le)
    have b : idx P.N j = l := Fin.ext (min_eq_left hj)
    rw [cell, a, b]
  have ans := edge_bound h.scale.positive (h.plain (.next r l s)) (h.plain (.cross r l s))
    (h.M (P.cell (i+1) j s)) (h.M (.aux r l s)) (h.X (.grid r.castSucc l s))
  unfold table
  rw [he]
  exact ans

theorem read_ratio (one : z.f P.unit = 1) (h : Noise n B z) :
    z.X = (z.M^2+1)*base z.f ∧ z.M < 4*((base z.f)^P.J)^2 := by
  have := P.wide
  apply ratio h.scale (fun i => table z.f i 0 .one) one rfl (by have := P.jpos; omega)
    _ h.off
  exact fun i hi => edge h i (by omega) 0 (by omega) _

theorem first_row (one : z.f P.unit = 1) (h : Noise n B z) (i : ℕ) (hi : i ≤ P.N)
    (j : ℕ) (hj : j ≤ P.N) (s : Start d D) :
    table z.f i j s = (base z.f)^i * table z.f 0 j s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [first_step h.scale (read_ratio one h).1 (edge h i hi j hj s), ih (by omega),
      pow_succ', mul_assoc]

theorem exact_grid (one : z.f P.unit = 1) (h : Noise n B z) :
    ∀ i ≤ P.N, ∀ j ≤ P.N, ∀ s,
      table z.f i j s = (base z.f)^i * z.M^j * first z.f s := by
  intro i hi j hj s
  have he (k : ℕ) (hk : k < P.N) : table z.f 0 (k+1) s = z.M*table z.f 0 k s := by
    have hr := h.plain (.second true ⟨k,hk⟩ s)
    have hr' : |table z.f P.J (k+1) s - z.f (.inl (P.cell P.J k s,2))| ≤ B := hr
    have ht : |z.f (.inl (P.cell P.J k s,2)) - z.M*table z.f P.J k s| ≤ B := h.M _
    have lt : |table z.f P.J (k+1) s - z.M*table z.f P.J k s| ≤ 2*B := by
      rw [abs_le] at *
      omega
    have jw : P.J ≤ P.N := by have := P.wide; omega
    rw [first_row one h _ jw _ hk, first_row one h _ jw _ hk.le] at lt
    apply sub_eq_zero.mp
    apply shifted h.scale (read_ratio one h).2
    rw [mul_sub, mul_left_comm (base z.f ^ P.J) z.M]
    exact lt
  have hs : table z.f 0 j s = z.M^j * first z.f s := by
    induction j with
    | zero => simp [first]
    | succ k ih => rw [he _ hj, ih (by omega), pow_succ', mul_assoc]
  rw [first_row one h i hi j hj, hs, mul_assoc]

noncomputable def answer (f : P.Free ℤ) := digit (first f ∘ start D)

/-- Growing cutoff for the original low-cost test. The recovered tuple is
the actual array of digit slots. The code equation is retained for parity. -/
theorem decode {bd : Bool} (hz : On bd z) (hm : 1 ≤ z.M) (low : cubic n z ≤ z.M) :
    P.Solves n (answer z.f) ∧ z.M = code P.J (base z.f) (answer z.f) := by
  obtain ⟨b,h⟩ := noise hz.2.1 hm low
  have good := exact_grid hz.1 h
  have hp := (read_ratio hz.1 h).2
  have jn := P.wide
  have jp := P.jpos
  have one : first z.f .one = 1 := hz.1
  have hx : base z.f ≠ 0 := by
    intro eq
    rw [eq, zero_pow (show P.J ≠ 0 by omega)] at hp
    norm_num at hp
    omega
  have hshift {q : ℤ} (hq : |(base z.f)^P.J * q| ≤ b) : q = 0 :=
    shifted h.scale hp (hq.trans (by have := h.scale.error; omega))
  apply P.accepted (first z.f) hx one
  · intro w
    have hs := h.scaled w
    rw [good _ (by omega) 0 (by omega), pow_zero, mul_one] at hs
    exact small_slot (by omega) hp hs
  · have moving := h.plain .input
    rw [residual, good _ (by omega) 0 (by omega), good _ (by omega) 0 (by omega),
      pow_zero, mul_one, one, mul_one, mul_comm n, ← mul_sub] at moving
    exact sub_eq_zero.mp (hshift moving)
  · intro e
    have r := h.plain (.eqn true e)
    change |(P.expr e).read (table z.f) P.J 0| ≤ b at r
    rw [Read.read_exact good _ _ _ (by simpa using P.fits e), pow_zero, mul_one] at r
    exact hshift r

theorem cutoff {bd : Bool} (no : ¬P.Accepts n) (hz : On bd z) : |z.M| ≤ cubic n z := by
  have lb := lower n hz.2.1
  rw [abs_le]
  by_cases hm : 1 ≤ z.M
  · have h : z.M < cubic n z := by
      by_contra! bad
      exact no ⟨_, (decode hz hm bad).1⟩
    omega
  · omega

end Squares.Digits.System
