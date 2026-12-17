import CubicBoundaryComparison

namespace CubicBoundaryGrid
open CubicPolyhedra CubicSingularJoins CubicStationaryContact CubicBoundaryComparison
open TernaryLeading TernarySlices IntegerLineOptimizer
variable {n : ℕ}
abbrev Box (x : Space n) := ∀ i, |x i|≤1
abbrev Near (x y : Space n) (h : ℝ) := ∀ i,|x i-y i|≤h
private theorem prodB {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) : |a*b|≤1 := by
  rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one

private theorem sum_bound (f : Objective (n+1)) (g : Monomial (n+1) → ℝ) (L : ℝ)
    (val : ∀ m,|g m|≤L) :
    |(f.map fun p => (p.1:ℝ)*g p.2).sum| ≤ (mass f:ℝ)*L := by
  induction f with
  | nil => simp [mass]
  | cons p ps ih =>
    change |(p.1:ℝ)*g p.2+_|≤((|p.1|+mass ps:ℚ):ℝ)*L
    push_cast
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (val _) (abs_nonneg _)) ih

private theorem tri_bound (f : Objective (n+1)) {x y z : Space n} (X : Box x) (Y : Box y) (Z : Box z) :
    |tri f castQ x y z|≤(mass f:ℝ) := by
  simpa only [mul_one] using sum_bound f (atom x y z) 1 (by
    intro m; cases m <;> simp only [atom,abs_zero] <;> first | exact prodB (prodB (X _) (Y _)) (Z _) | norm_num)

def K (f : Objective (n+1)) : ℚ := 1+3*mass f

theorem coefficients (f : Objective (n+1)) {d : Space n} (D : Box d) (u : Space n) (hu : ‖u‖≤1) :
    |cubic f castQ u|≤(K f:ℝ) ∧ |polar f castQ u d|≤(K f:ℝ) ∧
    |dq f d u|≤(K f:ℝ) ∧ |CubicSecondOrder.quad f u|≤(K f:ℝ) ∧ |lin f u|≤(K f:ℝ) := by
  have U : Box u := fun i => (norm_le_pi_norm u i).trans hu
  have M : 0≤(mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have P := (abs_add_le (tri f castQ d u u+tri f castQ u d u) (tri f castQ u u d)).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add (tri_bound f D U U) (tri_bound f U D U))) (tri_bound f U U D))
  have Q := sum_bound f (dqMon d u) 2 (by
    intro m; cases m <;> simp [dqMon]; rename_i i j; exact (abs_add_le ..).trans (by linarith [prodB (D i) (U j),prodB (U i) (D j)]))
  have S := sum_bound f (fun m => CubicSecondOrder.monQ m u) 1 (by
    intro m; cases m <;> simp [CubicSecondOrder.monQ]; exact prodB (U _) (U _))
  have L := sum_bound f (fun m => match m with | .linear i => u i | _ => 0) 1 (by
    intro m; cases m <;> simp [U])
  have C := tri_bound f U U U
  change |cubic f castQ u|≤_ at C
  change |polar f castQ u d|≤_ at P
  change |dq f d u|≤_ at Q
  change |CubicSecondOrder.quad f u|≤_ at S
  change |lin f u|≤_ at L
  simp only [K,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

private theorem tri_lip (f : Objective (n+1)) {a b c d e g : Space n} {h : ℝ}
    (A : Box a) (B : Box b) (E : Box e) (G : Box g) (hh : 0≤h)
    (ad : Near a d h) (be : Near b e h) (cg : Near c g h) :
    |tri f castQ a b c-tri f castQ d e g|≤3*(mass f:ℝ)*h := by
  induction f with
  | nil => simp [tri,mass]
  | cons p ps ih =>
    have v : |atom a b c p.2-atom d e g p.2|≤3*h := by
      cases em : p.2 <;> simp only [atom,sub_self,abs_zero] <;> first | linarith | exact prod_diff (A _) (B _) (E _) (G _) (ad _) (be _) (cg _)
    change |(p.1:ℝ)*atom a b c p.2+tri ps castQ a b c-((p.1:ℝ)*atom d e g p.2+tri ps castQ d e g)|≤3*((|p.1|+mass ps:ℚ):ℝ)*h
    rw [show (p.1:ℝ)*atom a b c p.2+tri ps castQ a b c-((p.1:ℝ)*atom d e g p.2+tri ps castQ d e g)=
      (p.1:ℝ)*(atom a b c p.2-atom d e g p.2)+(tri ps castQ a b c-tri ps castQ d e g) by ring]
    apply (abs_add_le ..).trans; rw [abs_mul]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left v (abs_nonneg (p.1:ℝ)),ih]

theorem polar_lip (f : Objective (n+1)) {u v d e : Space n} {h : ℝ} (U : Box u) (V : Box v)
    (D : Box d) (E : Box e) (hh : 0≤h) (uv : Near u v h) (de : Near d e h) :
    |polar f castQ u d-polar f castQ v e|≤9*(mass f:ℝ)*h := by
  let A := tri f castQ d u u-tri f castQ e v v
  let B := tri f castQ u d u-tri f castQ v e v
  let C := tri f castQ u u d-tri f castQ v v e
  have eq : polar f castQ u d-polar f castQ v e=A+B+C := by unfold polar A B C; ring
  rw [eq]
  have a := tri_lip f D U V V hh de uv uv
  have b := tri_lip f U D E V hh uv de uv
  have c := tri_lip f U U V E hh uv uv de
  change |A|≤_ at a; change |B|≤_ at b; change |C|≤_ at c
  linarith only [abs_add_le (A+B) C,abs_add_le A B,a,b,c]

abbrev Grid (n N : ℕ) := Fin (n+1) → Fin (N+1)
def node {N : ℕ} (g : Grid n N) (i : Fin (n+1)) : ℚ := (g i).val/(N:ℚ)
def edge {N : ℕ} (g : Grid n N) := (∃ i,(g i).val=0) ∧ ∃ i,(g i).val=N
instance {N : ℕ} (g : Grid n N) : Decidable (edge g) := by unfold edge; infer_instance
def passes (f : Objective (n+1)) (N : ℕ) (b : Fin (n+1) → ℚ) : Bool :=
  decide (0<N ∧ ∀ g : Grid n N,edge g → 9*mass f+1≤(N:ℚ)*polar f castQ (node g) b)

theorem node_spec {N : ℕ} (hN : 0<N) (g : Grid n N) (hg : edge g) :
    (fun i => (node g i:ℝ))∈boundaryUnit n := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have val (i) : (node g i:ℝ)=(g i).val/(N:ℝ) := by simp [node]
  have b (i) : 0≤(node g i:ℝ) ∧ (node g i:ℝ)≤1 := by
    rw [val]; exact ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast Nat.le_of_lt_succ (g i).isLt)⟩
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hg
  have e : (node g j:ℝ)=1 := by rw [val,hj,div_self hn.ne']
  refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => ?_)) ?_,fun k => (b k).1,i,?_⟩
  · change |(node g k:ℝ)|≤_; rw [abs_of_nonneg (b k).1]; exact (b k).2
  · have h := norm_le_pi_norm (fun i => (node g i:ℝ)) j
    simpa [e] using h
  · change (node g i:ℝ)=0; rw [val,hi]; simp

theorem mesh_support {N : ℕ} (hN : 0<N) {u : Space n} (hu : u∈boundaryUnit n) :
    ∃ g : Grid n N,edge g ∧ (∀ i,u i=0 → (g i).val=0) ∧ Near u (fun i => (node g i:ℝ)) (1/(N:ℝ)) := by
  obtain ⟨one,pos,j,hj⟩ := hu
  have b (i) : u i≤1 := (le_abs_self _).trans ((norm_le_pi_norm u i).trans one.le)
  obtain ⟨k,_,hm⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
  have top : u k=1 := le_antisymm (b k) (by
    rw [←one]; exact (pi_norm_le_iff_of_nonneg (pos k)).mpr
      (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (pos i)]; exact hm i (Finset.mem_univ i)))
  let g : Grid n N := fun i => ⟨⌊(N:ℝ)*u i⌋₊,by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ⌊(N:ℝ)⌋₊ := Nat.floor_mono (by nlinarith [b i,(Nat.cast_nonneg N : (0:ℝ)≤N),mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (b i))])
      _ = N := Nat.floor_natCast N⟩
  refine ⟨g,⟨⟨j,by simp [g,hj]⟩,k,by simp [g,top]⟩,(fun i hi => by simp [g,hi]),fun i => ?_⟩
  have H : (0:ℝ)<N := by exact_mod_cast hN
  have lo := Nat.floor_le (mul_nonneg H.le (pos i))
  have hi := Nat.lt_floor_add_one ((N:ℝ)*u i)
  simp only [node,g,Rat.cast_div,Rat.cast_natCast]
  rw [abs_le]; constructor
  · apply (le_sub_iff_add_le).2
    rw [←neg_div,←add_div,(div_le_iff₀ H)]; linarith
  · apply (sub_le_iff_le_add).2
    rw [←add_div,(le_div_iff₀ H)]; linarith

theorem mesh {N : ℕ} (hN : 0<N) {u : Space n} (hu : u∈boundaryUnit n) :
    ∃ g : Grid n N,edge g ∧ Near u (fun i => (node g i:ℝ)) (1/(N:ℝ)) := by
  obtain ⟨g,hg,_,h⟩ := mesh_support hN hu
  exact ⟨g,hg,h⟩

private theorem cast_value (f : Objective (n+1)) (q b : Fin (n+1) → ℚ) :
    ((polar f castQ q b:ℚ):ℝ)=polar f castQ (fun i => (q i:ℝ)) (fun i => (b i:ℝ)) :=
  CubicSurfaceField.polar_cast (algebraMap ℚ ℝ) f q b

theorem margin_of_pass (f : Objective (n+1)) {d : Space n} (D : Box d)
    {N : ℕ} {b : Fin (n+1) → ℚ} (B : Box (fun i => (b i:ℝ)))
    (hd : Near d (fun i => (b i:ℝ)) (1/(N:ℝ))) (ok : passes f N b=true) :
    0<N ∧ ∀ u∈boundaryUnit n,1/(N:ℝ)≤polar f castQ u d := by
  obtain ⟨hn,test⟩ := of_decide_eq_true ok
  refine ⟨hn,fun u hu => ?_⟩
  obtain ⟨g,hg,hg'⟩ := mesh hn hu
  have nodeU := node_spec hn g hg
  have V : Box (fun i => (node g i:ℝ)) := fun i => (norm_le_pi_norm _ i).trans nodeU.1.le
  have U : Box u := fun i => (norm_le_pi_norm u i).trans hu.1.le
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have lip := (abs_le.mp (polar_lip f U V D B (by positivity) hg' hd)).1
  have check : 9*(mass f:ℝ)+1≤(N:ℝ)*((polar f castQ (node g) b:ℚ):ℝ) := by exact_mod_cast test g hg
  rw [cast_value] at check
  have err := mul_le_mul_of_nonneg_right lip hn'.le
  rw [neg_mul,mul_assoc,one_div,inv_mul_cancel₀ hn'.ne',mul_one] at err
  exact (div_le_iff₀ hn').mpr (by nlinarith only [err,check])

/-- A rational approximation routine is part of the numerical input. Its accuracy is
only used in the proof, including for termination of the search. -/
def Name (n : ℕ) := ℕ → Fin (n+1) → ℚ
def Names (b : Name n) (d : Space n) := ∀ N : ℕ,0<N →
    Box (fun i => (b N i:ℝ)) ∧ Near d (fun i => (b N i:ℝ)) (1/(N:ℝ))

theorem terminates (f : Objective (n+1)) (d : Space n) (D : Box d)
    (pos : ∀ u∈boundaryUnit n,0<polar f castQ u d) (b : Name n) (name : Names b d) :
    ∃ N,passes f N (b N)=true := by
  obtain ⟨c,hc,mar⟩ := curvature_margin f d pos
  obtain ⟨N,nn⟩ := exists_nat_gt ((18*(mass f:ℝ)+1)/c)
  have M : 0≤(mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have coeff := (div_lt_iff₀ hc).mp nn
  have hN : 0<(N:ℝ) := (div_pos (by linarith) hc).trans nn
  have hn : 0<N := by exact_mod_cast hN
  obtain ⟨B,err⟩ := name N hn
  refine ⟨N,decide_eq_true ⟨hn,fun g hg => ?_⟩⟩
  have un := node_spec hn g hg
  let v : Space n := fun i => (node g i:ℝ)
  have V : Box v := fun i => (norm_le_pi_norm v i).trans un.1.le
  have same : Near v v (1/(N:ℝ)) := fun i => by simp
  have h := (abs_le.mp (polar_lip f V V D B (by positivity) same err)).2
  have hh := mul_le_mul_of_nonneg_right h hN.le
  rw [mul_assoc,one_div,inv_mul_cancel₀ hN.ne',mul_one] at hh
  have lb := mul_le_mul_of_nonneg_left (mar v un) hN.le
  have lower : 9*(mass f:ℝ)+1≤(N:ℝ)*((polar f castQ (node g) (b N):ℚ):ℝ) := by
    rw [cast_value]; change 9*_+1≤_*polar f castQ v _
    nlinarith only [hh,lb,coeff]
  exact_mod_cast lower

def radius (f : Objective (n+1)) (N : ℕ) : ℚ := max 1 (8*K f*N)
def atGrid (f : Objective 4) (a : Point 4) (N : ℕ) :=
  CubicBoundaryComparison.solve f a ⌈radius f N⌉₊ ⌈radius f N*(∑ i,|(a i:ℚ)|)⌉₊

attribute [local irreducible] CubicBoundaryComparison.solve RankThreeMinimum.solve

theorem at_grid_sample (f : Objective 4) (d : Space 3) (D : Box d) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (a : Point 4) (an : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0)
    (N : ℕ) (q : Fin 4 → ℚ) (B : Box (fun i => (q i:ℝ))) (approx : Near d (fun i => (q i:ℝ)) (1/(N:ℝ)))
    (ok : passes f N q=true) :
    Correct (evaluate f) nonneg (atGrid f a N) := by
  have pass : 0<N ∧ ∀ g : Grid 3 N,edge g → 9*mass f+1≤(N:ℚ)*polar f castQ (node g) q := of_decide_eq_true ok
  have hn := pass.1
  have margin := (margin_of_pass f D B approx ok).2
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have M := mass_nonneg f
  have k : (1:ℝ)≤(K f:ℝ) := by exact_mod_cast (show (1:ℚ)≤K f by unfold K; linarith)
  have rn : (radius f N:ℝ)=max 1 (8*(K f:ℝ)/(1/(N:ℝ))) := by simp [radius,div_div_eq_mul_div]
  apply solve_widths f d hd sd cop (K f) (1/(N:ℝ)) k (by positivity) margin (coefficients f D) a an ad
  · rw [←rn]
    have dn : ‖d‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr D
    have rpos : (0:ℝ)≤(radius f N:ℝ) := by rw [rn]; exact zero_le_one.trans (le_max_left ..)
    exact (show (radius f N:ℝ)*‖d‖≤(radius f N:ℝ) by nlinarith [mul_le_mul_of_nonneg_left dn rpos]).trans
      (by exact_mod_cast Nat.le_ceil (radius f N))
  · rw [←rn]
    exact_mod_cast Nat.le_ceil (radius f N*(∑ i,|(a i:ℚ)|))

theorem at_grid (f : Objective 4) (d : Space 3) (D : Box d) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (a : Point 4) (an : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0)
    (b : Name 3) (name : Names b d) (N : ℕ) (ok : passes f N (b N)=true) :
    Correct (evaluate f) nonneg (atGrid f a N) := by
  have h := name N ((of_decide_eq_true ok : 0<N ∧ ∀ g : Grid 3 N,edge g → 9*mass f+1≤(N:ℚ)*polar f castQ (node g) (b N)).1)
  exact at_grid_sample f d D hd sd cop a an ad N (b N) h.1 h.2 ok

def search (f : Objective 4) (a : Point 4) (b : Name 3) (existsPass : ∃ N,passes f N (b N)=true) :=
  atGrid f a (Nat.find existsPass)

theorem search_correct (f : Objective 4) (d : Space 3) (D : Box d) (hd : ∀ i,0<d i)
    (sd : singular f d) (cop : ∀ v : Space 3,(∀ i,0≤v i) → 0≤cubic f castQ v)
    (pos : ∀ u∈boundaryUnit 3,0<polar f castQ u d)
    (a : Point 4) (an : a≠0) (ad : ∑ i,(a i:ℝ)*d i=0) (b : Name 3) (name : Names b d) :
    Correct (evaluate f) nonneg (search f a b (terminates f d D pos b name)) :=
  at_grid f d D hd sd cop a an ad b name _ (Nat.find_spec (terminates f d D pos b name))

end CubicBoundaryGrid

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicBoundaryGrid.coefficients,
    `CubicBoundaryGrid.polar_lip,
    `CubicBoundaryGrid.node_spec,
    `CubicBoundaryGrid.mesh_support,
    `CubicBoundaryGrid.mesh,
    `CubicBoundaryGrid.margin_of_pass,
    `CubicBoundaryGrid.terminates,
    `CubicBoundaryGrid.at_grid_sample,
    `CubicBoundaryGrid.at_grid,
    `CubicBoundaryGrid.search_correct]
  let env ← getEnv
  for name in claims do
    unless (env.find? name).any (fun c => c matches .thmInfo _) do throwError "missing theorem {name}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
