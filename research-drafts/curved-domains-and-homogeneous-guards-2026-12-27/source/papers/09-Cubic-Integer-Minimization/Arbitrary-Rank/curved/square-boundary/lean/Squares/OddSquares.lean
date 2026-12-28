import Squares.Images

/-!
A norm representation of minus one modulo every positive odd integer.
At a prime power, scaling the two existing entries lifts the solution.
-/
namespace Squares.Pads

def NegOne (n : ℕ) := ∃ a b : ℤ, (n : ℤ) ∣ a^2+b^2+1

theorem prime (p : ℕ) (hp : p.Prime) : NegOne p := by
  have inst := Fact.mk hp
  obtain ⟨a,b,_,_,he⟩ := Nat.sq_add_sq_zmodEq p (-1)
  exact ⟨a,b,by simpa using Int.modEq_iff_dvd.mp he.symm⟩

theorem lift (p m : ℤ) (h : p ∣ m) (ho : Odd p)
    {a b : ℤ} (he : m ∣ a^2+b^2+1) :
    ∃ x y : ℤ, m*p ∣ x^2+y^2+1 := by
  obtain ⟨t,ht⟩ := ho
  obtain ⟨r,hr⟩ := h
  obtain ⟨k,hk⟩ := he
  let s := t+1
  let u := 1+m*k*s
  refine ⟨u*a,u*b,-k+r*k^2*(2*s-s^2+m*k*s^2),?_⟩
  calc
    _ = u^2*(m*k-1)+1 := by rw [← hk]; ring
    _ = _ := by dsimp [u,s]; rw [hr,ht]; ring

theorem power (p n : ℕ) (hp : p.Prime) (ho : Odd (p^n)) : NegOne (p^n) := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    rw [pow_succ] at ho ⊢
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp ho
    cases n with
    | zero => simpa using prime p hp
    | succ n =>
      obtain ⟨a,b,he⟩ := ih ha
      have h : (p : ℤ) ∣ ((p^(n+1) : ℕ) : ℤ) := by rw [pow_succ,Nat.cast_mul]; exact dvd_mul_left _ _
      have op : Odd (p : ℤ) := by exact_mod_cast hb
      unfold NegOne
      rw [Nat.cast_mul]
      exact lift _ _ h op he

theorem combine {m n : ℤ} (hc : IsCoprime m n) (a b : ℤ) :
    ∃ c : ℤ, a ≡ c [ZMOD m] ∧ b ≡ c [ZMOD n] := by
  obtain ⟨u,v,h⟩ := hc
  refine ⟨a+u*m*(b-a),Int.modEq_iff_dvd.mpr ⟨u*(b-a),by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(a-b),?_⟩⟩
  linear_combination (b-a)*h

theorem product {m n : ℕ} (hc : m.Coprime n) (hm : NegOne m) (hn : NegOne n) :
    NegOne (m*n) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc'⟩ := hn
  obtain ⟨x,hx,hx'⟩ := combine hc.isCoprime a c
  obtain ⟨y,hy,hy'⟩ := combine hc.isCoprime b d
  refine ⟨x,y,?_⟩
  rw [Nat.cast_mul]
  have pass {m a b : ℤ} (hx : a ≡ x [ZMOD m]) (hy : b ≡ y [ZMOD m])
      (h : m ∣ a^2+b^2+1) : m ∣ x^2+y^2+1 := by
    have hh := Int.modEq_iff_dvd.mp ((hx.pow 2).add (hy.pow 2))
    convert dvd_add h hh using 1
    ring
  exact hc.isCoprime.mul_dvd (pass hx hy ha) (pass hx' hy' hc')

theorem odd_sum (n : ℕ) (h : Odd n) : NegOne n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p k hp => exact power _ _ hp h
  | coprime m n _ _ hc hm hn =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp h
    exact product hc (hm ha) (hn hb)

theorem odd_mod {s : ℤ} (hs : 0 < s) (ho : Odd s) :
    ∃ a b k : ℤ, a^2+b^2+1 = s*k := by
  have h : Odd s.toNat := by
    rw [Nat.odd_iff]
    rw [Int.odd_iff] at ho
    omega
  obtain ⟨a,b,k,hk⟩ := odd_sum _ h
  exact ⟨a,b,k,by rwa [Int.toNat_of_nonneg hs.le] at hk⟩

end Squares.Pads
