import CubicOrbitCertificates
import CubicLatticeProgram

/-! Enumerate arbitrary algebraic projections and integral transformations. The input needs no computed number field, normal closure or unit basis. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine
open scoped Classical
variable {D : Dialect} {A B C : Context}

namespace Powers
variable {k m : ℕ}

def readMap (a : ℕ → ℝ*) (k z : ℕ) : Op (Index k) :=
  lin fun ij => a (fieldAt (fieldAt z (col ij.1)) (col ij.2))

def readFamily (a : ℕ → ℝ*) (k m z : ℕ) (i : Fin m) := readMap a k (fieldAt z i.val)
def integral (n : ℕ) : ℝ* := integer n

theorem family_all {a : ℕ → ℝ*} {u : Fin m → Op (Index k)}
    (h : ∀ i j l, ∃ z, a z = u i (unitV l) j) : ∃ z, readFamily a k m z = u := by
  choose v hv using h
  let colMap := finSuccEquiv k
  refine ⟨arrayCode fun i => arrayCode fun j => arrayCode fun l =>
    v i (colMap j) (colMap l),?_⟩
  funext i
  refine MapV.ext_units fun l => ?_
  funext j
  simp [readFamily,readMap,col,colMap,lin_unit,hv]

theorem read_alg (D : Dialect) (k z) : AlgMap (readMap D.coeff k z) := by
  intro x hx i
  rw [readMap,lin_apply]
  exact Alg.sum fun j _ => (hx j).mul (D.alg _)

theorem alg_all (D : Dialect) {u : Fin m → Op (Index k)} (h : ∀ i, AlgMap (u i)) :
    ∃ z, readFamily D.coeff k m z = u :=
  family_all fun i j l => D.all _ (h i (unitV_alg l) j)

theorem read_z (k z) : ZMap (readMap integral k z) :=
  lattice_lin fun _ => ⟨_,rfl⟩

theorem z_all {u : Fin m → Op (Index k)} (h : ∀ i, ZMap (u i)) :
    ∃ z, readFamily integral k m z = u := by
  refine family_all ?_
  intro i j l
  obtain ⟨z,hz⟩ := h i (unitV_zed l) j
  exact ⟨signedCode z,by rw [integral,integer_signedCode,hz]⟩

def powers (m z : ℕ) (i j : Fin m) : ℤ := integer (fieldAt (fieldAt z i.val) j.val)

theorem powers_all (Z : Fin m → Fin m → ℤ) : ∃ z, powers m z = Z :=
  ⟨arrayCode fun i => arrayCode fun j => signedCode (Z i j),by funext i j;simp [powers]⟩

structure Sheet where
  m : ℕ
  left : ℕ
  right : ℕ
  pos : ℕ
  neg : ℕ
  w : ℕ
  L : ℕ
  z : ℕ

namespace Sheet

def pack (s : Sheet) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair s.m s.left) (Nat.pair s.right s.pos))
    (Nat.pair (Nat.pair s.neg s.w) (Nat.pair s.L s.z))

def read (z : ℕ) : Sheet :=
  let a := z.unpair.1.unpair
  let b := z.unpair.2.unpair
  ⟨a.1.unpair.1,a.1.unpair.2,a.2.unpair.1,a.2.unpair.2,
    b.1.unpair.1,b.1.unpair.2,b.2.unpair.1,b.2.unpair.2⟩

@[simp] theorem read_pack (s : Sheet) : read s.pack = s := by simp [read,pack]

def Fits {f : Marked (Index k)} (c : Cover f (Fin m)) (u v : Fin m → Op (Index k)) :=
  (∀ i, (c.d i).A = u i) ∧ ∀ i, (c.d i).Y = v i

def Checks (s : Sheet) (U : Refutations D) (F : FrameBook (Index k))
    (f : Marked (Index k)) (b : ℕ) (x : Space (Index k)) : Prop :=
  ∀ c : Cover f (Fin s.m),
    Fits c (readFamily D.coeff k s.m s.left) (readFamily D.coeff k s.m s.right) →
    HasBasis (array D s.m s.m s.w) s.L (powers s.m s.z) c
      (readFamily integral k s.m s.pos) (readFamily integral k s.m s.neg) →
    U.Test F c (letters (readFamily integral k s.m s.pos) (readFamily integral k s.m s.neg))
      s.w s.L b x

end Sheet

namespace Refutations
variable {f : Marked (Index k)} {c : Cover f (Fin m)} {F : FrameBook (Index k)}
  {x : Space (Index k)} {b : ℕ}

def Screens (U : Refutations D) (F : FrameBook (Index k)) (f : Marked (Index k))
    (b : ℕ) (x : Space (Index k)) : Prop :=
  ∀ z ≤ b, (Sheet.read z).Checks U F f b x

theorem screens (U : Refutations D) (hF : F.Lattice (fun x => f.time x = 1))
    (ht : f.time x = 1) (hx : ZedV x) (b) : U.Screens F f b x :=
  fun _ _ _ _ h => U.test h hF ht hx b

theorem includes (U : Refutations D) (a : c.UnitBasis) :
    ∃ d w L, a.bases = array D m m w ∧ ∀ b ≥ d, ∀ x, U.Screens F f b x →
      U.Test F c a.gen w L b x := by
  obtain ⟨l,hl⟩ := alg_all D (u := fun i => (c.d i).A) fun i => (c.alg i).1
  obtain ⟨r,hr⟩ := alg_all D (u := fun i => (c.d i).Y) fun i => (c.alg i).2
  obtain ⟨p,hp⟩ := z_all (u := a.pos) fun i => (a.pairs i).pos.lattice
  obtain ⟨n,hn⟩ := z_all (u := a.neg) fun i => (a.pairs i).neg.lattice
  obtain ⟨w,hw⟩ := array_all D a.alg_base
  obtain ⟨L,Z,hZ⟩ := rank_exists a.onto
  obtain ⟨z,hz⟩ := powers_all Z
  let s : Sheet := ⟨m,l,r,p,n,w,L,z⟩
  refine ⟨s.pack,w,L,hw.symm,fun b hb x hh => ?_⟩
  have h := hh _ hb
  rw [Sheet.read_pack] at h
  have hf : Sheet.Fits c (readFamily D.coeff k m l) (readFamily D.coeff k m r) :=
    ⟨fun i => (congrFun hl i).symm,fun i => (congrFun hr i).symm⟩
  have ht := h c hf
  change HasBasis (array D m m w) L (powers m z) c (readFamily integral k m p)
      (readFamily integral k m n) → U.Test F c
        (letters (readFamily integral k m p) (readFamily integral k m n)) w L b x at ht
  rw [hw,hz,hp,hn] at ht
  exact ht (basis a hZ)

end Refutations
end Powers

#print axioms Powers.Refutations.screens
#print axioms Powers.Refutations.includes
end CubicMin.Machine
