import CubicProofSpace

/-! Finite coding for systems of equations and strict inequalities in characters, allowing zero rows and zero variables. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.Powers
open scoped Classical



def coefficient (r : ℕ) (i : Fin (count r)) := (atRow r i).unpair.1
def exponent (r : ℕ) (i : Fin (count r)) := (atRow r i).unpair.2

def readRow (D : Dialect) (m r : ℕ) : PowerRow (Fin m) where
  I := Fin (count r)
  a i := D.coeff (coefficient r i)
  l i := linear m (exponent r i)
  alg _ := D.alg _
  int _ := linear_int _ _

def rowAt (s : ℕ) (j : Fin (count s)) := (atRow s j).unpair.1
def strictAt (s : ℕ) (j : Fin (count s)) := decide ((atRow s j).unpair.2 = 1)

def readSystem (D : Dialect) (m s : ℕ) : PowerSystem (Fin m) where
  J := Fin (count s)
  row j := readRow D m (rowAt s j)
  strict := strictAt s

theorem listing {I : Type} [Fintype I] (f : I → ℕ) :
    ∃ r, ∃ e : Fin (count r) ≃ I, ∀ i, atRow r i = f (e i) := by
  let e := Fintype.equivFin I
  let v := Nat.pair (Fintype.card I) (arrayCode fun i => f (e.symm i))
  have hv : count v = Fintype.card I := by simp [count,v]
  refine ⟨v,(finCongr hv).trans e.symm,fun i => ?_⟩
  unfold atRow
  rw [show v.unpair.2 = _ from congrArg Prod.snd (Nat.unpair_pair _ _)]
  exact fieldAt_array _ (Fin.cast hv i)

variable {m : ℕ} {ι : Type} [Fintype ι]

structure Same (R S : PowerRow ι) where
  e : R.I ≃ S.I
  a : ∀ i, R.a i = S.a (e i)
  l : ∀ i, R.l i = S.l (e i)

theorem Same.eval {R S : PowerRow ι} (h : Same R S) (z : Space ι) : R.eval z = S.eval z := by
  refine Fintype.sum_equiv h.e _ _ fun i => ?_
  rw [PowerRow.term,PowerRow.term,h.a,h.l]

theorem row_all (D : Dialect) (R : PowerRow (Fin m)) :
    ∃ r, Nonempty (Same (readRow D m r) R) := by
  choose a ha using fun i => D.all _ (R.alg i)
  choose l hl using fun i => linear_all (R.int i)
  obtain ⟨r,e,he⟩ := listing fun i => Nat.pair (a i) (l i)
  refine ⟨r,⟨e,?_,?_⟩⟩
  · change ∀ i : Fin (count r), D.coeff (coefficient r i) = R.a (e i)
    intro i
    simp only [coefficient,he,Nat.unpair_pair,ha]
  · change ∀ i : Fin (count r), linear m (exponent r i) = R.l (e i)
    intro i
    simp only [exponent,he,Nat.unpair_pair,hl]

#print axioms listing
#print axioms Same.eval
#print axioms row_all
end CubicMin.Machine.Powers
