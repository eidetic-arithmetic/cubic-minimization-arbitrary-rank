import Squares.Coordinates

/-! Total-degree bounds over ℤ for the actual coordinate polynomials. -/
namespace Squares

open MvPolynomial

variable {d e : ℕ}

private def Dg (p : MP d) (r : ℕ) := p.totalDegree ≤ r

namespace Dg

variable {p q : MP d} {r s : ℕ}

private theorem up (hp : Dg p r) (h : r ≤ s) : Dg p s := le_trans hp h

private theorem add (hp : Dg p r) (hq : Dg q r) : Dg (p+q) r :=
  (totalDegree_add _ _).trans (max_le hp hq)

private theorem sub (hp : Dg p r) (hq : Dg q r) : Dg (p-q) r :=
  (totalDegree_sub _ _).trans (max_le hp hq)

private theorem mul (hp : Dg p r) (hq : Dg q s) : Dg (p*q) (r+s) :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem sq (hp : Dg p r) : Dg (p^2) (r+r) := by
  rw [pow_two]
  exact hp.mul hp

private theorem int (n : ℤ) : Dg (n : MP d) 0 := by
  have h : (n : MP d) = (C n : MP d) := by simp
  rw [h]
  exact (totalDegree_C n).le

private theorem var (i : Coord d) : Dg (X i : MP d) 1 := (totalDegree_X _).le

private theorem sum {I : Type} [Fintype I] (f : I → MP d) (hf : ∀ i, Dg (f i) r) :
    Dg (∑ i, f i) r := totalDegree_finsetSum_le fun i _ => hf i

private theorem v (i : Slot d) : Dg ((unpack X : Point d (MP d)).s.v i) 1 := by
  simp only [unpack]
  split
  · exact var _
  · simp [Dg]

private theorem gate (C : Circuit d e) (r : Report d e) :
    Dg (C.report (unpack X : Point d (MP d)).s r) 1 := by
  cases r with
  | small i =>
    cases i with
    | one => change Dg (0 : MP d) 1; simp [Dg]
    | digit i => exact v (.data (.digit i))
    | prod i j => exact v (.data (.prod i j))
  | step i j =>
    exact ((v (.horner i j)).sub (v (.data (cell i j)))).sub
      (var (.u (pos i (j.val+1))))
  | stepP i j =>
    exact ((var (.p (.horner i j))).sub (var (.p (.data (cell i j))))).sub
      (var (.q (pos i (j.val+1))))
  | lifted i => exact (v (.lift i)).sub (var (.u (.data i)))
  | liftedP i => exact (var (.p (.lift i))).sub (var (.q (.data i)))
  | last i => exact (v (pos i 0)).sub (var (.p (.data (top i))))
  | lastP i => exact (var (.p (.lift (top i)))).sub (var (.u (pos i 0)))
  | gate j =>
    unfold Circuit.report Circuit.lin
    exact sum _ (fun a => (int _).mul (v (.lift a)))

private theorem guardDegree {x m t a b c u w : MP d}
    (hx : Dg x 1) (hm : Dg m 1) (ht : Dg t 1)
    (ha : Dg a 1) (hb : Dg b 1) (hc : Dg c 1) (hu : Dg u 1) (hw : Dg w 1) :
    Dg (guard x m t a b c u w) 3 := by
  have h2 : Dg (2 : MP d) 0 := by simpa using (int (d := d) 2)
  have lead := ht.mul (ha.sq.add hb.sq)
  have crossX := (h2.mul hx).mul ((hc.mul ha).add (hu.mul hb))
  have crossM := (h2.mul hm).mul ((hb.mul ha).add (hw.mul hb))
  have core := (lead.sub crossX).sub crossM
  have h : 2 ≤ 3 := by decide
  exact (((core.add (hc.sq.up h)).add (hb.sq.up h)).add (hu.sq.up h)).add (hw.sq.up h)

private theorem col (i : Slot d) : Dg ((unpack X : Point d (MP d)).col i) 3 :=
  guardDegree (var .x) (var .m) (var .t) (v i) (var (.p i)) (var (.u i))
    (var (.q i)) (var (.w i))

private theorem core (C : Circuit d e) : Dg (C.core (unpack X : Point d (MP d))) 3 :=
  (sum _ col).add ((sum _ (fun r => (gate C r).sq)).up (by decide))

end Dg

theorem fixed_degree (C : Circuit d e) (K : ℤ) : (C.fixed K).totalDegree ≤ 3 := by
  have a := (Dg.int (d := d) K).sq.mul (Dg.core C)
  have b := Dg.sum (fun i => (X (Coord.pad (d := d) i) : MP d)^2)
    (fun _ => (Dg.var _).sq)
  exact (a.add (b.up (by decide))).sub ((Dg.var .x).up (by decide))

theorem form_degree (C : Circuit d e) (K n : ℤ) : (C.form K n).totalDegree ≤ 3 := by
  rw [form_eq]
  have h : Dg (C.fixed K) 3 := fixed_degree C K
  have a := (Dg.int (d := d) K).mul (Dg.var (indexLift (.digit C.input)))
  have b := (Dg.int (d := d) n).mul ((Dg.int K).mul (Dg.var (indexLift .one)))
  exact h.add ((a.sub b).sq.up (by decide))

end Squares
