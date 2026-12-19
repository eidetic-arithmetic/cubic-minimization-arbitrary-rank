import CubicRealFrame
import CubicPowerCover

/-! Compile the finite direction test with rational matrix
enclosures. Real quantifiers cover the input vector and the entire
uncertainty box for the logarithms. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF
open PowerSystem
variable {Γ ι : Type} [Fintype ι] {M : Op ι} {x : Space Γ → Space ι}

def Tuple.member {V : Submodule ℝ* (Space ι)} (a : Tuple x) (h : RatSpace V) :
    Check fun u => x u ∈ V := by
  let s := h.equations.choose
  have hs := h.equations.choose_spec
  exact (Check.allMem s fun l hl => (a.form (hs.1 l hl).alg).eq Expr.zero).congr
    fun _ _ => (hs.2 _).symm

def Tuple.squared (a : Tuple x) : Expr fun u => measure (x u) :=
  Expr.sum fun i => (a.get i).pow 2

def Tuple.inBox {X : Space Γ → Entries ι ι} (t : Tuple X) (B : Bracket M) (b) :
    Check fun u => B.In b (X u) :=
  Check.each fun i => ((t.get i).sub (Expr.lit (B.rat b i).alg)).abs.le
    (Expr.lit (margin_rat b).alg)

def Tuple.gaps {z : Space Γ → Space ι} (a : Tuple x) (t : Tuple z) (s : PowerSystem ι)
    {v : Space ι} (hv : ZedV v) (b : ℕ) :
    Check fun u => s.Gap v (z u) (margin b * gauge (x u)) :=
  let y : Tuple (fun _ : Space Γ => v) := Tuple.lit hv.rat.alg
  let c := (Expr.lit (margin_rat b).alg).mul a.height
  Check.each fun j => Check.each fun i => Check.each fun k =>
    let l := (s.row j).int
    ((y.form (l k).rat.alg).lt (y.form (l i).rat.alg)).imp
      ((t.form (l k).rat.alg).le ((t.form (l i).rat.alg).sub c))

def Check.direction (d : SignDomain M) {v} (hv : ZedV v) :
    Check fun _ : Space Γ => d.Direction v := by
  let a : Tuple (fun _ : Space Γ => v) := Tuple.lit hv.rat.alg
  exact ((a.member d.big).both (a.member d.small).neg).congr fun _ _ =>
    ⟨fun ha => ⟨hv.rat,ha.1,ha.2⟩,fun h => ⟨h.mem,h.out⟩⟩

variable [DecidableEq ι]

def Check.somePoint (b : ℕ) (P : Space Γ → Space ι → Prop)
    (a : ∀ e : ι → Small b, Check fun u => P u (point e)) :
    Check fun u => ∃ v, ZedV v ∧ Box b v ∧ P u v :=
  (Check.any a).congr fun _ _ => by
    refine ⟨fun ⟨e,h⟩ => ⟨_,point_zed e,point_box e,h⟩,?_⟩
    rintro ⟨v,hv,hb,hp⟩
    obtain ⟨e,rfl⟩ := point_of hv hb
    exact ⟨e,hp⟩

def Tuple.shorter (a : Tuple x) (d : SignDomain M) (b : ℕ) :
    Check fun u => Shorter d b (x u) :=
  Check.allPoints b (fun u y => y ∈ d.U → measure (x u) ≤ measure (x u + y)) fun e =>
    let y := Tuple.lit (Γ := Γ) (point_zed e).rat.alg
    (y.member d.small).imp (a.squared.le (a.add y).squared)

def Tuple.covers (a : Tuple x) (d : SignDomain M) (s : PowerSystem ι) (B : Bracket M) (b : ℕ) :
    Check fun u => ∀ A, StdV A → B.In b A →
      ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧
        s.Gap v (lin A (x u)) (margin b * gauge (x u)) := by
  let t : Tuple (fun u : Space (Γ ⊕ ι × ι) => u ∘ Sum.inr) := Tuple.last
  let x' := a.lift (ι × ι)
  refine Check.allV (fun u A => B.In b A → ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧
    s.Gap v (lin A (x u)) (margin b * gauge (x u))) ((t.inBox B b).imp ?_)
  exact Check.somePoint b _ fun e => (Check.direction d (point_zed e)).both
    (x'.gaps (t.asMap x') s (point_zed e) b)

def coverTest (d : SignDomain M) (s : PowerSystem ι) (B : Bracket M) (b : ℕ) :
    Check fun _ : Space Empty => Covers d s B b := by
  let x : Tuple (fun u : Space (Empty ⊕ ι) => u ∘ Sum.inr) := Tuple.last
  exact Check.allV (fun _ y => y ∈ d.V → Shorter d b y → ¬Box b y →
    ∀ A, StdV A → B.In b A → ∃ v, ZedV v ∧ Box b v ∧ d.Direction v ∧
      s.Gap v (lin A y) (margin b * gauge y))
    ((x.member d.big).imp ((x.shorter d b).imp ((x.box b).neg.imp (x.covers d s B b))))

def Decision.coverNumber (R : Decision) (d : SignDomain M) (s : PowerSystem ι)
    (h : LogEnvelope M) (hl : LogEntries M) :
    {b // Covers d s (bracket hl.std) b} := by
  let c := fun b => coverTest d s (bracket hl.std) b
  have he : ∃ b, R.run (c b).code = true := by
    obtain ⟨b,hb⟩ := cover d s (bracket hl.std) h hl.std
    exact ⟨b,(R.correct (c b)).mpr hb⟩
  exact ⟨Nat.find he,(R.correct (c _)).mp (Nat.find_spec he)⟩

#print axioms Decision.coverNumber
end CubicMin.RCF
