import Squares.Family

/-!
The gate for a strip consists exclusively of polynomial equalities and
univariate inequalities. The null case applies to the whole progression.
-/

namespace Squares.One.Search
open Curve

def Seek.joinRay {P Q : ℤ → Prop} (s : Seek (∀ x ≥ 0, P x)) (t : Seek (∀ x ≥ 0, Q x)) :
    Seek (∀ x ≥ 0, P x ∧ Q x) :=
  (s.both t).iff ⟨fun h x hx => ⟨h.1 x hx,h.2 x hx⟩,
    fun h => ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩⟩

def Seek.eachRay {I : Type} [Fintype I] {P : I → ℤ → Prop}
    (s : ∀ i, Seek (∀ x ≥ 0, P i x)) : Seek (∀ x ≥ 0, ∀ i, P i x) :=
  (Seek.all s).iff ⟨fun h x hx i => h i x hx,fun h i x hx => h x hx i⟩

def Curve.eqRay (a b : Curve) : Seek (∀ x ≥ 0, a x = b x) :=
  ((a.le b).joinRay (b.le a)).iff (by simp only [le_antisymm_iff])

def Curve.absRay (a b : Curve) : Seek (∀ x ≥ 0, |a x| ≤ b x) :=
  ((a.le b).joinRay ((-a).le b)).iff (by
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    rw [abs_le,minus_run]; omega)

namespace Family
variable {I : Type} [Fintype I] [DecidableEq I] (F : Family I)
   (i : I) (B : ℤ) (A p : Curve) (u : I → Curve)

def Null := ∀ x ≥ 0, F.b i x = 0 ∧ ∀ j, F.G i j x = 0

def Gate :=
  F.Null i ∨ ∀ x ≥ 0, Test (F.row x) (F.priceAt x) i (p x) B (A x) (fun j => u j x)

def seekGate : Seek (F.Gate i B A p u) := by
  let L := A*p + total fun j => F.b j*u j
  let tr := total fun j => F.G j j
  let col (j : I) := total fun r => F.G j r * u r
  let diag := Seek.eachRay fun j => (F.G j j).ray
  let price := L.absRay A
  let coeff := Seek.eachRay fun j => (col j).eqRay (if j=i then A else k 0)
  let base : Seek (∀ _x : ℤ, 0 ≤ _x → 3 ≤ B) :=
    (Seek.check (3 ≤ B)).iff ⟨fun h _ _ => h,fun h => h 0 le_rfl⟩
  let active := diag.joinRay (coeff.joinRay (((k 0).lt A).joinRay
    (((k 0).lt (u i)).joinRay (price.joinRay
      (base.joinRay ((tr * u i).le (k B*A)))))))
  let nil := ((F.b i).eqRay (k 0)).joinRay (Seek.eachRay fun j => (F.G i j).eqRay (k 0))
  refine (nil.either active).iff ?_
  simp only [Gate,Null,Test,priceAt,row,L,tr,col,plus_run,prod_run,k_run,total_run,
    apply_ite Curve.run,ite_apply]

def Reduce := ∃ (i : I) (B : ℤ) (A p : Curve) (u : I → Curve),
  0 ≤ B ∧ F.Gate i B A p u ∧ ∀ j : Set.Icc (-B) B, (F.pin i (p+k j)).Good

theorem Reduce.sound (h : F.Reduce) : F.Good := by
  obtain ⟨i,B,A,p,u,hb,gate,rest⟩ := h
  intro x hx z
  refine strip (H := F.row x) (b := F.priceAt x) (c := F.c x)
    (i := i) (p := p x) (u := fun j => u j x) (A := A x) (fun j l => F.symm j l x)
    hb (gate.imp (fun h => h x hx) (fun h => h x hx)) ?_ z
  intro j hj y
  exact rest ⟨j,abs_le.mp hj⟩ _ hx y

theorem reduce_of_good (h : F.Good) (hb : 0 ≤ B) (gate : F.Gate i B A p u) :
    F.Reduce := by
  refine ⟨i,B,A,p,u,hb,gate,fun j x hx y => ?_⟩
  rw [pin_val]
  exact h x hx _

/-- The callback handles only types with one fewer member. -/
def seekReduce (smaller : ∀ i : I, ∀ G : Family (Rest i), Seek G.Good) :
    Seek F.Reduce :=
  Seek.any fun i => (Supply.coded ℤ).some fun B => book.some fun A =>
    book.some fun p => (book.vec I).some fun u =>
      (Seek.check (0 ≤ B)).both ((F.seekGate i B A p u).both
        (Seek.all fun j : Set.Icc (-B) B => smaller i (F.pin i (p+k j))))

end Family
end Squares.One.Search
