import CubicRatioEstimate

/-! The table bound, with a fixed coefficient depending on the
comparison term, implies exactly the required lower estimate for
every regular subsum of the original row. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.UnitEstimate
open Hyperreal ArchimedeanClass Filter PowerSystem
variable {K J : Type} [Field K] [Fintype J] {M : Op J} {r : PowerRow J}
  {t : Table K r.I J} {f : K →+* ℝ}

theorem size_gauge (z : J → ℤ) : coeRingHom (size z) = gauge (zvec z) := by
  simp only [size,gauge,map_add,map_one,map_sum,map_abs,map_intCast,zvec]

theorem size_outside {z : J → ℤ} {n : ℕ} (h : ¬Box n (zvec z)) : (n:ℝ) ≤ size z := by
  by_contra! hn
  apply h
  intro j
  have hh := coe_le_coe.mpr ((le_size z j).trans hn.le)
  change coeRingHom _ ≤ coeRingHom _ at hh
  rw [map_abs,map_intCast,map_natCast] at hh
  exact hh

theorem Represents.lower (h : Represents r M t f) {z : J → ℤ} {s : Finset r.I}
    {i : r.I} (ha : r.a i ≠ 0) {d D : ℝ} {b : ℝ*} (hd : coeRingHom d = b)
    (hc : coeRingHom D = (1 + ∑ j, |r.a j|) / |r.a i|)
    (hb : D * |f (t.vec z i)| ≤ Real.exp (d * size z) * |f (∑ j ∈ s, t.vec z j)|) :
    (1 + ∑ j, |r.a j|) * exponential (r.l i (M (zvec z)) - b * gauge (zvec z)) ≤
      |∑ j ∈ s, r.term (M (zvec z)) j| := by
  have hh := coe_le_coe.mpr hb
  change coeRingHom _ ≤ coeRingHom _ at hh
  have hv : coeRingHom (Real.exp (d * size z)) = exponential (b * gauge (zvec z)) := by
    rw [← hd,← size_gauge,← map_mul]
    rfl
  rw [map_mul,map_mul,map_abs,map_abs,hv,hc,
    show coeRingHom (f (t.vec z i)) = _ from h.term z i,
    show coeRingHom (f (∑ j ∈ s, t.vec z j)) = _ from h.sum z s,
    PowerRow.term,abs_mul,abs_of_pos (exponential_pos _),← mul_assoc,
    div_mul_cancel₀ _ (abs_ne_zero.mpr ha)] at hh
  rw [exponential_sub,← mul_div_assoc,div_le_iff₀ (exponential_pos _),mul_comm (|∑ _ ∈ _, _|)]
  exact hh

theorem lower (H : TableGap) (hl : LogEntries M) (ha : ∀ i, r.a i ≠ 0) (b : ℕ) :
    ∃ c : ℕ, ∀ x, ZedV x → ¬Box c x → r.Regular (M x) →
      r.Lower (M x) (margin b * gauge x) := by
  classical
  by_contra! hn
  choose x hx ho hr hf using hn
  choose z he using fun n => (hx n).exact
  obtain ⟨K,_,_,f,t,h⟩ := representation hl ha
  have hz (B : ℝ) : ∀ᶠ n in along, B ≤ size (z n) := by
    obtain ⟨m,hm⟩ := exists_nat_ge B
    filter_upwards [eventually_nat m] with n hmn
    exact hm.trans ((Nat.cast_le.mpr hmn).trans (size_outside (by rw [he];exact ho n)))
  have hr' : ∀ᶠ n in along, Regular (t.val (z n)) := Eventually.of_forall fun n =>
    (h.regular _).mpr (by rw [he];exact hr n)
  have hb : coeRingHom (stdPart (margin b)) = margin b := (margin_rat b).std
  have hd : 0 < stdPart (margin b) := by
    apply coe_pos.mp
    change 0 < coeRingHom (stdPart (margin b))
    rw [hb]
    exact margin_pos b
  have hs : ∀ᶠ n in along, r.Lower (M (x n)) (margin b * gauge (x n)) := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ s
    · let A := (1 + ∑ j, |r.a j|) / |r.a i|
      have hc : Std A := (Std.one.add (Std.sum fun j _ => (r.alg j).std.abs)).div
        (r.alg i).std.abs
      filter_upwards [subsum H f hi hz hr' hd (stdPart A)] with n hh
      rw [← he n]
      exact fun _ => h.lower (ha i) hb hc hh
    exact Eventually.of_forall fun _ h' => (hi h').elim
  obtain ⟨n,hn'⟩ := hs.exists
  exact hf n hn'

theorem bounds (R : TableRatios) (H : TableGap) : UnitBounds :=
  ⟨fun hl _ ha => ratios R hl ha,fun hl _ ha => lower H hl ha⟩

#print axioms bounds
end CubicMin.UnitEstimate
