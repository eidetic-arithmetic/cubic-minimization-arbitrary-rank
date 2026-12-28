import Squares.Decoder
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Finiteness of all lattice sublevels at nonmembers

A finite range calculation is used in place of asymptotic notation.
The estimates allow nonzero table errors throughout.
-/

namespace Squares

def Few {α β : Type} (S : Set α) (f : α → β) : Prop := (f '' S).Finite

namespace Few

variable {α β γ δ : Type} {S : Set α} {f : α → β} {g : α → γ}

theorem pair (hf : Few S f) (hg : Few S g) (op : β → γ → δ) :
    Few S (fun z => op (f z) (g z)) := by
  apply (Set.Finite.image2 op hf hg).subset
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_, ⟨z,hz,rfl⟩, _, ⟨z,hz,rfl⟩,rfl⟩

theorem app {t : α → β → δ} (ht : Few S t) (hf : Few S f) :
    Few S (fun z => t z (f z)) := ht.pair hf (fun a b => a b)

theorem const (c : β) : Few S (fun _ => c) := by
  apply (Set.finite_singleton c).subset
  rintro _ ⟨z,_,rfl⟩
  rfl

theorem pi {ι : Type} [Fintype ι] (v : α → ι → β) (hv : ∀ i, Few S (fun z => v z i)) :
    Few S v := by
  let sets (i : ι) : Set β := (fun z => v z i) '' S
  let inst (i : ι) : Fintype (sets i) := Set.Finite.fintype (hv i)
  let out (w : ∀ i, sets i) := fun i => (w i).val
  apply (Set.finite_univ.image out).subset
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨fun i => ⟨v z i, z, hz, rfl⟩, Set.mem_univ _, rfl⟩

theorem of_abs (b : ℤ) {v : α → ℤ} (h : ∀ z ∈ S, |v z| ≤ b) : Few S v := by
  apply (Set.finite_Icc (-b) b).subset
  rintro _ ⟨z,hz,rfl⟩
  exact abs_le.mp (h z hz)

theorem add {a b : α → ℤ} (ha : Few S a) (hb : Few S b) : Few S (fun z => a z + b z) :=
  ha.pair hb (· + ·)

theorem sub {a b : α → ℤ} (ha : Few S a) (hb : Few S b) : Few S (fun z => a z - b z) :=
  ha.pair hb (· - ·)

theorem mul {a b : α → ℤ} (ha : Few S a) (hb : Few S b) : Few S (fun z => a z * b z) :=
  ha.pair hb (· * ·)

theorem sq {a : α → ℤ} (ha : Few S a) : Few S (fun z => a z ^ 2) := by
  simpa [pow_two] using ha.mul ha

theorem solve {a b : α → ℤ} (hb : Few S b) (h : Few S (fun z => a z - b z)) :
    Few S a := by simpa using h.add hb

theorem recover {a b : α → ℤ} (ha : Few S a) (h : Few S (fun z => a z - b z)) :
    Few S b := by simpa using ha.sub h

end Few

variable {d e : ℕ} {C : Circuit d e} {n K H : ℤ} {bd : Bool}

theorem finite_bounded_tables (C : Circuit d e) (n B : ℤ) (S : Set (Point d ℤ))
    (hS : ∀ z ∈ S, z.On bd) (hx : Few S Point.x)
    (he : ∀ z ∈ S, C.energy n z ≤ B) (hr : ∀ z ∈ S, padCost z.pad ≤ B) :
    S.Finite := by
  have charges (z) (hz : z ∈ S) := C.charges n (hS z hz).2.1
  have rc (j) : Few S (fun z => C.report z.s j) :=
    Few.of_abs B fun z hz => ((charges z hz).check j).trans (he z hz)
  have uc (i) : Few S (fun z => z.s.u i - z.x*z.s.v i) :=
    Few.of_abs B fun z hz => ((charges z hz).u i).trans (he z hz)
  have pc (i) : Few S (fun z => z.s.p i - z.m*z.s.v i) :=
    Few.of_abs B fun z hz => ((charges z hz).p i).trans (he z hz)
  have data (a : Entry d) : Few S (fun z => z.s.v (.data a)) := by
    cases a with
    | one => exact Few.of_abs 1 fun z hz => by rw [(hS z hz).1]; simp
    | digit i => exact rc (.small (.digit i))
    | prod i j => exact rc (.small (.prod i j))
  have row (i : Row d) (k : ℕ) (hk : k ≤ d) : Few S (fun z => z.h i k) := by
    induction hk using Nat.decreasingInduction with
    | self => simpa [Point.h] using data (top i)
    | of_succ k hk ih =>
      let j : Fin d := ⟨k,hk⟩
      have u : Few S (fun z => z.s.u (pos i (k+1))) :=
        Few.solve (hx.mul ih) (uc (pos i (k+1)))
      change Few S (fun z => z.s.v (pos i j.val))
      simp only [pos_fin]
      exact Few.solve (data (cell i j)) (Few.solve u (rc (.step i j)))
  have v (a : Slot d) : Few S (fun z => z.s.v a) := by
    cases a with
    | data i => exact data i
    | horner i j => simpa only [Point.h, pos_fin] using row i j.val j.isLt.le
    | lift i => exact Few.solve (Few.solve (hx.mul (data i)) (uc _)) (rc (.lifted i))
  have p0 : Few S (fun z => z.s.p (.data .one)) :=
    Few.recover (row none 0 (Nat.zero_le _)) (rc (.last none))
  have hm : Few S Point.m := by
    apply Few.solve p0
    apply Few.of_abs B
    intro z hz
    have a := ((charges z hz).p (.data .one)).trans (he z hz)
    rw [(hS z hz).1, mul_one, abs_sub_comm] at a
    exact a
  have p (i) : Few S (fun z => z.s.p i) := Few.solve (hm.mul (v i)) (pc i)
  have u (i) : Few S (fun z => z.s.u i) := Few.solve (hx.mul (v i)) (uc i)
  have q (i) : Few S (fun z => z.s.q i) :=
    Few.solve (hx.mul (p i)) (Few.of_abs B fun z hz =>
      ((charges z hz).q i).trans (he z hz))
  have w (i) : Few S (fun z => z.s.w i) :=
    Few.solve (hm.mul (p i)) (Few.of_abs B fun z hz =>
      ((charges z hz).w i).trans (he z hz))
  have ht : Few S Point.t := by
    apply Few.solve hx.sq
    apply Few.solve hm.sq
    apply Few.of_abs B
    intro z hz
    have zf := hS z hz
    rw [abs_of_nonneg (by linarith only [zf.2.1] : 0 ≤ z.t-z.x^2-z.m^2)]
    exact (C.slack_le n zf.2.1 zf.1).trans (he z hz)
  have pad : Few S Point.pad := by
    apply Few.pi
    intro i
    apply Few.of_abs B
    intro z hz
    exact (abs_le_square _).trans ((charge (fun k => z.pad k^2) (fun _ => sq_nonneg _) i).trans
      (hr z hz))
  have table : Few S Point.s :=
    (((((Few.const (@Table.mk d ℤ)).app (Few.pi _ v)).app (Few.pi _ p)).app
      (Few.pi _ u)).app (Few.pi _ q)).app (Few.pi _ w)
  have all : Few S (fun z => z) :=
    (((((Few.const (@Point.mk d ℤ)).app hx).app hm).app ht).app table).app pad
  simpa [Few] using all

def Circuit.sublevel (C : Circuit d e) (K n : ℤ) (bd : Bool) (H : ℤ) :=
  {z : Point d ℤ | z.On bd ∧ C.cubic K n z ≤ H}

theorem nonmember_finite (hd : 2 ≤ d) (hK : 6 ≤ K) (hn : ¬ C.Accepts n)
    (bd : Bool) (H : ℤ) : (C.sublevel K n bd H).Finite := by
  have bound (z) (hz : z ∈ C.sublevel K n bd H) : |z.x| ≤ |H| := by
    obtain ⟨hz,h⟩ := hz
    have neg := (C.lower K n hz.2.1).trans h
    have hH := le_abs_self H
    have h0 := abs_nonneg H
    rw [abs_le]
    by_cases hx : 1 ≤ z.x
    · have hu := nonmember_cutoff hd hK hn hz hx
      omega
    · omega
  apply finite_bounded_tables C n (2*|H|) (C.sublevel K n bd H) (bd := bd) (fun _ h => h.1) (Few.of_abs _ bound)
  · intro z hz
    have a := C.energy_le n hz.1.2.1 (show 1 ≤ K by omega)
    have b := abs_le.mp (bound z hz)
    linarith only [a, b.2, hz.2, le_abs_self H]
  · intro z hz
    have ht := hz.2
    have a := mul_nonneg (sq_nonneg K) (C.energy_nonneg n hz.1.2.1)
    have b := abs_le.mp (bound z hz)
    unfold Circuit.cubic at ht
    linarith only [a, b.2, ht, le_abs_self H]

end Squares
