import Squares.IntegralReadings

/-! Turning integer polynomial formulas on independent coordinates into
polynomial witnesses with total-degree bounds. -/
noncomputable section
namespace Squares.One
open MvPolynomial

def Fits {I : Type} (f : (I → ℤ) → ℤ) (n : ℕ) : Prop :=
  ∃ p : MvPolynomial I ℤ, p.totalDegree ≤ n ∧ ∀ z, eval z p = f z

namespace Fits
variable {I K : Type} {f g : (I → ℤ) → ℤ} {n m : ℕ}

theorem up (hf : Fits f n) (le : n ≤ m) : Fits f m := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans le,he⟩

theorem const (c : ℤ) : Fits (I := I) (fun _ => c) 0 :=
  ⟨C c,(totalDegree_C _).le,fun _ => eval_C _⟩

theorem var (i : I) : Fits (fun z => z i) 1 := ⟨X i,(totalDegree_X _).le,fun _ => eval_X _⟩

theorem affine [Fintype I] (h : AffineInt f) : Fits f 1 := by
  obtain ⟨A,hA,he⟩ := Lattice.affine_polynomials (J := Unit) (fun z _ => f z)
    (fun x y => funext fun _ => h x y)
  exact ⟨A (),hA (),fun z => congrFun (congrFun he z) ()⟩

theorem add (hf : Fits f n) (hg : Fits g n) : Fits (fun z => f z+g z) n := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),fun z => by rw [map_add,he,hh]⟩

theorem sub (hf : Fits f n) (hg : Fits g n) : Fits (fun z => f z-g z) n := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),fun z => by rw [map_sub,he,hh]⟩

theorem scale (c : ℤ) (hf : Fits f n) : Fits (fun z => c*f z) n := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨C c*p,(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp),fun z => by rw [map_mul,he,eval_C]⟩

theorem sq (hf : Fits f n) : Fits (fun z => (f z)^2) (n+n) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p*p,(totalDegree_mul _ _).trans (Nat.add_le_add hp hp),fun z => by simp only [map_mul,he,pow_two]⟩

theorem sum [Fintype K] (v : K → (I → ℤ) → ℤ) (hv : ∀ i, Fits (v i) n) :
    Fits (fun z => ∑ i, v i z) n := by
  choose p hp he using hv
  exact ⟨∑ i, p i,totalDegree_finsetSum_le (fun i _ => hp i),fun z => by simp only [map_sum,he]⟩

end Fits
end Squares.One
