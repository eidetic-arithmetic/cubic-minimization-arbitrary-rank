import CubicRealBatch
import CubicRealRank
import CubicTiltTest
import CubicUnitGroup

/-! Compile the frame inequalities and their exceptional hyperplane
retests. The same normalized point is used in every word test. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.RCF.Tuple
variable {Γ ι β : Type} [Fintype ι] {x y : Space Γ → Space ι}

def height (a : Tuple x) : Expr fun u => gauge (x u) :=
  Expr.one.add (Expr.sum fun i => (a.get i).abs)

def clear (a : Tuple x) (D : FrameBook ι) (r) : Check fun u => D.Clear r (x u) :=
  Check.allMem (D.avoid r) fun l hl => ((a.form (D.proper r l hl).1.alg).eq Expr.zero).neg

def bounds (a : Tuple x) {X : Space Γ → Entries ι ι}
    (t : Tuple X) (D : FrameBook ι) (r) : Check fun u => D.Bounds r (x u) (X u) :=
  t.injective.both (Check.bound r fun i _ => Check.each fun j =>
    let l := a.form (D.alg i)
    let d := (t.asMap (lit (unitV_alg j))).form (D.alg i)
    let ratio := d.div l
    (d.eq (l.mul ratio)).both
      (Check.bound r fun m _ => ((ratio.abs.pow m).pow 2).le
        ((Expr.nat (D.C r)).mul a.height)))

def trial (a : Tuple x) (D : FrameBook ι) (r b) : Check fun u => D.Trial r b (x u) :=
  Check.exV (fun u X => D.Bounds r (x u) X ∧ DiscreteAt b X)
    (((a.lift (ι × ι)).bounds last D r).both (last.discreteAt b))

def retest [Fintype β] {f : Marked ι} {c : Cover f β} (a : Tuple x) (d : Tuple y)
    (D : FrameBook ι) (G : c.Group) (b : ℕ) :
    Check fun u => D.Retest G.gen b (x u) (y u) :=
  Check.bound b fun r _ => (a.clear D r).imp <|
    Check.someMem (words G.gen (Fintype.card ι ^ (D.avoid r).card)) fun g hg =>
      (d.map (G.valid (g := g) ⟨_,hg⟩).1.rat.alg).trial D r b

#print axioms retest
end CubicMin.RCF.Tuple
