import CubicCertificateLattice
import CubicCertificateIdentities

namespace CubicCertificateChain
open CubicNormCertificates CubicCertificateLattice

/-- Identities in ordinary integer arithmetic, with no reference to the algorithm. -/
def compatible (f : Expr) : List Step → Prop
  | [] => True
  | s::tail => (∀ x, s.form.val (applyMap s.quad x) = (f.val x)^2) ∧ compatible s.form tail

def lastForm (f : Expr) : List Step → Expr
  | [] => f
  | s::tail => lastForm s.form tail

def residues (m : ℤ) (r : Vec) : List Step → Vec
  | [] => r
  | s::tail => residues m (reduce m (applyMap s.quad r)) tail

theorem checks_all_identities {f : Expr} {steps : List Step} (m : ℤ) (r : Vec)
    (ok : compatible f steps) : walk m f r steps = some (lastForm f steps, residues m r steps) := by
  induction steps generalizing f r with
  | nil => rfl
  | cons s tail ih =>
    have H : (s.form.sub s.quad).equal (.mul f f) = true := (Expr.equal_iff _ _).mpr (by
      intro x
      simpa only [Expr.val_sub,Expr.val,applyMap,pow_two] using ok.1 x)
    simp only [walk,H,if_true,lastForm,residues]
    exact ih _ ok.2

/-- For a compatible chain and a correct terminal norm identity the modular
coset test accepts exactly when the actual integer endpoint lies on the lattice. -/
theorem accepts_iff_in_coset (f : Expr) (A : Mat) (c : Vec) (T n : ℤ)
    (steps : List Step) (B : Map3) (unit : f.val seed = 1) (good : compatible f steps)
    (pos : 0 < n) (bound : n ≤ T)
    (terminal : ∀ x, f.val (applyMap B x) = n * (lastForm f steps).val x) :
    (∃ lift : Vec, verify f A c T ⟨steps,B,n,lift⟩ = true) ↔
      ∃ y : Vec, applyMap B (expandPoint seed steps) = c+A.mulVec y := by
  let r := residues A.det (reduce A.det seed) steps
  have pass := checks_all_identities A.det (reduce A.det seed) good
  have start (i) : Int.ModEq A.det (seed i) (reduce A.det seed i) := by simp [Int.ModEq,reduce]
  obtain ⟨_,hh⟩ := walk_sound unit start pass
  have H (i) : Int.ModEq A.det (applyMap B (expandPoint seed steps) i) (applyMap B r i) :=
    Expr.val_modEq hh (B i)
  have last : (f.sub B).equal (.mul (.c n) (lastForm f steps)) = true :=
    (Expr.equal_iff _ _).mpr (by intro x; simpa only [Expr.val_sub,Expr.val,applyMap] using terminal x)
  have eqn (lift : Vec) : verify f A c T ⟨steps,B,n,lift⟩ = true ↔ applyMap B r = c+A.mulVec lift := by
    simp [verify,pass,unit,pos,bound,last,r]
  constructor
  · rintro ⟨lift,hl⟩
    exact coset_of_residue A c _ _ _ ((eqn lift).mp hl) (fun i => (H i).symm)
  · rintro ⟨y,hy⟩
    obtain ⟨lift,hl⟩ := coset_of_residue A c _ _ _ hy H
    exact ⟨lift,(eqn lift).mpr hl⟩

end CubicCertificateChain
