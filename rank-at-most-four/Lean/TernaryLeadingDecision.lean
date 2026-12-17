import TernarySignProjection
import TernaryCriticalTail

/-! A coefficient-only copositivity decision for ternary cubics.
Normalize the first two coordinates by their sum and test a binary cubic
on each resulting fiber. -/
namespace TernaryLeadingDecision
open CubicPolyhedra IntegerLineOptimizer TernaryLeading TernarySecondOrder
open RationalPolynomialMesh TernarySignProjection
local infixl:65 " +ₚ " => add
local infixl:68 " *ₚ " => mul
local infixl:65 " -ₚ " => sub

def factor (i : Fin 3) : Coeffs := ![[1,-1],[0,1],[1]] i
def countY (i : Fin 3) : ℕ := if i=2 then 1 else 0
def atom (k : ℕ) (b : ℚ) : Monomial 3 → Coeffs
  | .cubic i j l => if countY i+countY j+countY l=k then [b]*ₚfactor i*ₚfactor j*ₚfactor l else []
  | _ => []
def coefficient (k : ℕ) : Objective 3 → Coeffs
  | [] => []
  | (b,m)::f => atom k b m +ₚ coefficient k f

def profile (f : Objective 3) : Profile :=
  ⟨coefficient 3 f,coefficient 2 f,coefficient 1 f,coefficient 0 f⟩

private theorem atom_value (b r : ℚ) (m : Monomial 3) (w y : ℝ) :
    BinaryCriticalRays.cubic (val (atom 3 b m) r:ℝ) (val (atom 2 b m) r:ℝ)
        (val (atom 1 b m) r:ℝ) (val (atom 0 b m) r:ℝ) w y =
      (b:ℝ)*monH m ![(1-(r:ℝ))*w,(r:ℝ)*w,y] := by
  have first : val [1,-1] r=1-r := by simp [val]; ring
  have second : val [0,1] r=r := by simp [val]
  have coord (i : Fin 3) : ![(1-(r:ℝ))*w,(r:ℝ)*w,y] i=
      (val (factor i) r:ℝ)*(if i=2 then y else w) := by
    fin_cases i <;> norm_num [factor,first,second,Fin.ext_iff] <;> simp +decide
  cases m with
  | cubic i j k =>
    simp only [monH,coord]
    by_cases hi : i=2 <;> by_cases hj : j=2 <;> by_cases hk : k=2 <;>
      simp [atom,countY,hi,hj,hk,BinaryCriticalRays.cubic] <;> ring
  | _ => simp [atom,BinaryCriticalRays.cubic,monH]

theorem fiber (f : Objective 3) (r : ℚ) (w y : ℝ) :
    BinaryCriticalRays.form ((profile f).atQ r) w y=
      form f ![(1-(r:ℝ))*w,(r:ℝ)*w,y] := by
  induction f with
  | nil => simp [profile,coefficient,Profile.atQ,BinaryCriticalRays.form,BinaryCriticalRays.cubic,form]
  | cons p f ih =>
    obtain ⟨b,m⟩ := p
    have hm := atom_value b r m w y
    simp only [profile,Profile.atQ,BinaryCriticalRays.form,BinaryCriticalRays.cubic,coefficient,at_add,Rat.cast_add] at ih ⊢
    change _=(b:ℝ)*monH m _+form f _
    rw [← ih,← hm]; unfold BinaryCriticalRays.cubic; ring

def simplex (p : Profile) : Profile :=
  ⟨p.a-ₚp.b+ₚp.c-ₚp.d,p.b-ₚ[2]*ₚp.c+ₚ[3]*ₚp.d,p.c-ₚ[3]*ₚp.d,p.d⟩
theorem simplex_at (p : Profile) (r : ℚ) :
    (simplex p).atQ r=BinaryCubicDecision.simplex (p.atQ r) := by
  simp [simplex,Profile.atQ,BinaryCubicDecision.simplex]

def formula (f : Objective 3) := unitFormula (simplex (profile f))
theorem fiber_test (f : Objective 3) (r : ℚ) :
    (formula f).eval r=true ↔ ∀ w y : ℝ,0≤w → 0≤y → 0≤form f ![(1-(r:ℝ))*w,r*w,y] := by
  rw [formula,unit_spec,simplex_at,← BinaryCubicDecision.copositive,BinaryCubicDecision.copositive_correct]
  unfold BinaryCriticalRays.Copositive
  simp only [fiber]

def test (f : Objective 3) : Bool :=
  let F := formula f
  let D := size F.atoms
  decide (∀ i : Fin (D+1),F.eval ((i.val:ℚ)/D)=true)

theorem test_correct (f : Objective 3) : test f=true ↔ copositive f := by
  let F := formula f
  let ps := F.atoms
  let D := size ps
  have hD : 0<(D:ℚ) := by exact_mod_cast size_pos ps
  change decide (∀ i : Fin (D+1),F.eval ((i.val:ℚ)/D)=true)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro grid x hx
    let w := x 0+x 1
    let y := x 2
    have hw : 0≤w := add_nonneg (hx 0) (hx 1)
    let r := if w=0 then 0 else x 1/w
    have hr : r∈Set.Icc (0:ℝ) 1 := by
      by_cases hz : w=0
      · simp [r,hz]
      · rw [show r=x 1/w from if_neg hz]
        exact ⟨div_nonneg (hx 1) hw,(div_le_one (lt_of_le_of_ne hw (Ne.symm hz))).2
          (le_add_of_nonneg_left (hx 0))⟩
    have he : ![(1-r)*w,r*w,y]=x := by
      by_cases hz : w=0
      · have ha := hx 0; have hb := hx 1
        change x 0+x 1=0 at hz
        have h0 : x 0=0 := by linarith
        have h1 : x 1=0 := by linarith
        funext i; fin_cases i <;> simp [r,w,y,h0,h1]
      · have hm : r*w=x 1 := by simp [r,hz]
        funext i; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) i
        · change (1-r)*w=x 0; rw [sub_mul,one_mul,hm]; dsimp [w]; ring
        · exact hm
        · rfl
    let g := fun a : ℝ => form f ![(1-a)*w,a*w,y]
    have hg : Continuous g := (form_cont f).comp (continuous_pi (fun i => by
      fin_cases i <;> simp <;> fun_prop))
    suffices 0≤g r by simpa only [g,he] using this
    apply RationalPolynomialMesh.nonnegative_on_interval ps g hg hr
    intro q hq hnr
    obtain ⟨i,hi⟩ := sample ps ⟨(by exact_mod_cast hq.1.le),(by exact_mod_cast hq.2)⟩ hnr
    have agree := F.agree q ((i.val:ℚ)/D) (fun p hp => by
      have h := hi p hp; rw [← val_cast] at h; exact_mod_cast h)
    exact (fiber_test f q).1 (agree.trans (grid i)) w y hw (hx 2)
  · intro h i
    have hr : (i.val:ℚ)/D≤1 := (div_le_one hD).2 (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    have hr0 : 0≤(i.val:ℚ)/D := by positivity
    apply (fiber_test f _).2
    intro w y hw hy
    apply h; intro j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) j
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) hw
    · exact mul_nonneg (by exact_mod_cast hr0) hw
    · exact hy

end TernaryLeadingDecision
