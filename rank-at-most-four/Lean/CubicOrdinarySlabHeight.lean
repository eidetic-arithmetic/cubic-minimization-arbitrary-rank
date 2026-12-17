import CubicSupportedHeight

namespace CubicOrdinarySlabHeight
open CubicDeformedBox CubicPolarChart CubicSupportedHeight CubicIntegerJets CubicPolyhedra CubicSingularJoins Metric
open CubicBoundaryComparison CubicBoundaryGrid TernarySlices
open scoped BigOperators Topology
variable {n : ℕ}

private theorem polar_cont (f : Objective n) (d : V n) : Continuous (fun u : V n => polar f castQ u d) := by
  have ct (a b c : V n → V n) (A : Continuous a) (B : Continuous b) (D : Continuous c) :
      Continuous (fun u => tri f castQ (a u) (b u) (c u)) := by
    induction f with
    | nil => exact continuous_const
    | cons t f ih =>
      apply Continuous.add _ ih
      apply Continuous.mul continuous_const
      cases t.2 <;> simp only [atom] <;> fun_prop
  exact ((ct (fun _ => d) id id continuous_const continuous_id continuous_id).add
    (ct id (fun _ => d) id continuous_id continuous_const continuous_id)).add
    (ct id id (fun _ => d) continuous_id continuous_id continuous_const)

private theorem not_span (d u : V n) (j : Fin n) (dj : d j≠0) (uj : u j=0) (un : ‖u‖=1) :
    u∉Submodule.span ℝ {d} := by
  intro mem; obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp mem
  have v := congrFun e j
  change s*d j=u j at v; rw [uj] at v
  have ss : s=0 := (mul_eq_zero.mp v).resolve_right dj
  rw [ss,zero_smul] at e
  simp [←e] at un

theorem ordinary_isolated (f : Input (n+1)) (d : V (n+1)) (D : d∈box (n+1)) (j : Fin (n+1))
    (one : d j=1) (sg : singular (objective f) d)
    (ord : ∀ u : V (n+1),u∉Submodule.span ℝ {d} → 0 < P f u d) :
    ∃ rho : ℝ,0 < rho ∧ ∀ v∈box (n+1),v j=1 → C f v=0 → v∈closedBall d rho → v=d := by
  classical
  let T := sphere (0 : V (n+1)) 1 ∩ {u | u j=0}
  have compact : IsCompact T := (isCompact_sphere (0 : V (n+1)) 1).inter_right (isClosed_eq (continuous_apply j) continuous_const)
  have uni : ∃ c : ℝ,0 < c ∧ ∀ u∈T,c≤P f u d := by
    by_cases t : T.Nonempty
    · obtain ⟨u,hu,m⟩ := compact.exists_isMinOn t (polar_cont (objective f) d).continuousOn
      have norm : ‖u‖=1 := by simpa only [mem_sphere,dist_zero_right] using hu.1
      exact ⟨_,ord u (not_span d u j (by rw [one]; norm_num) hu.2 norm),fun v hv => m hv⟩
    · exact ⟨1,zero_lt_one,fun u hu => (t ⟨u,hu⟩).elim⟩
  obtain ⟨c,cp,bd⟩ := uni
  let K : ℝ := CubicBoundaryGrid.K (objective f)
  have k : 0 < K := by
    have m : 0≤TernaryLeading.mass (objective f) := TernaryLeading.mass_nonneg _
    dsimp [K,CubicBoundaryGrid.K]; positivity
  refine ⟨c/(2*K),div_pos cp (by positivity),?_⟩
  intro v _ vj zero close
  by_contra diff
  let r := ‖v-d‖
  have rp : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr diff)
  let u : V (n+1) := r⁻¹ • (v-d)
  have un : ‖u‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]; exact inv_mul_cancel₀ rp.ne'
  have uj : u j=0 := by simp [u,vj,one]
  have ut : u∈T := ⟨by simpa only [mem_sphere,dist_zero_right] using un,uj⟩
  have scale : r • u=v-d := by rw [show u=r⁻¹ • (v-d) from rfl,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have equal : (fun i => d i+r*u i)=v := by
    funext i; have h := congrFun scale i; change r*u i=v i-d i at h; linarith
  have H := expansion (objective f) (castQ (K:=ℝ)) d u r
  rw [equal,show cubic (objective f) castQ v=0 from zero,value_at_singular _ _ sg,sg u] at H
  have bu : Box d := fun i => (abs_of_nonneg (D.1 i)).trans_le (D.2 i)
  have est : |C f u|≤K := (coefficients (objective f) bu u un.le).1
  have rb : r≤c/(2*K) := by simpa only [mem_closedBall,dist_eq_norm] using close
  have rb' := (le_div_iff₀ (by positivity : 0 < 2*K)).mp rb
  have mult := mul_le_mul_of_nonneg_left (abs_le.mp est).1 rp.le
  have good : 0 < P f u d+r*C f u := by linarith [bd u ut]
  have result := mul_pos (sq_pos_of_pos rp) good
  change 0=0+r*0+r^2*P f u d+r^3*C f u at H
  nlinarith only [result,H]

def slabWidth (f : Input 4) := (8*(1+3*mass f)*(cap 8 f+1)).toNat


theorem tube (f : Input 4) (d : V 4) (D : d∈box 4) (j : Fin 4) (one : d j=1)
    (sg : singular (objective f) d) (cop : ∀ v : V 4,(∀ i,0≤v i) → 0≤C f v)
    (ord : ∀ u : V 4,u∉Submodule.span ℝ {d} → 0 < P f u d)
    (x : Point 4) (hx : TernarySlices.nonneg x) :
    ∃ y : Point 4,TernarySlices.nonneg y ∧ evaluate (objective f) y≤evaluate (objective f) x ∧
      ((∃ i,y i≤(slabWidth f:ℤ)) ∨ CubicBoundaryComparison.close d (slabWidth f) y) := by
  let b := cap 8 f
  let c : ℝ := 1/((b:ℝ)+1)
  have bp : 0≤b := cap_nonneg 8 f
  have dp : (0:ℝ)<(b:ℝ)+1 := by exact_mod_cast (show (0:ℤ)<b+1 by omega)
  have cp : 0 < c := one_div_pos.mpr dp
  have iso := ordinary_isolated f d D j one sg ord
  have margin (u : V 4) (hu : u∈boundaryUnit 3) (side : ∃ i,0 < d i ∧ u i=0) : c≤P f u d := by
    obtain ⟨z,dz,uz⟩ := side
    have U : u∈box 4 := ⟨hu.2.1,fun i => (le_abs_self _).trans ((norm_le_pi_norm u i).trans hu.1.le)⟩
    obtain ⟨k,_,mx⟩ := Finset.exists_max_image Finset.univ u ⟨j,Finset.mem_univ _⟩
    have norm : ‖u‖≤u k := (pi_norm_le_iff_of_nonneg (hu.2.1 k)).mpr (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (hu.2.1 i)]; exact mx i (Finset.mem_univ _))
    have uk : u k=1 := le_antisymm (U.2 k) (hu.1 ▸ norm)
    apply (facet_margin f d u D U j z k one uz uk (value_at_singular _ _ sg) (fun v hv => cop v hv.1) iso _).le
    intro v V vz vk
    apply ord v; intro span
    obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp span
    have atZ := congrFun e z
    change s*d z=v z at atZ; rw [vz] at atZ
    have sz := (mul_eq_zero.mp atZ).resolve_right dz.ne'
    rw [sz,zero_smul] at e
    have := congrFun e k; simp [vk] at this
  have m : 0≤ mass f := mass_nonneg f
  have M : TernaryLeading.mass (objective f)=(mass f:ℚ) := by
    simp [TernaryLeading.mass,mass,objective,Int.cast_list_sum,List.map_map,Function.comp_def]
  let k : ℝ := CubicBoundaryGrid.K (objective f)
  have ke : k=1+3*(mass f:ℝ) := by simp [k,CubicBoundaryGrid.K,M]
  have kp : 1≤k := by rw [ke]; exact_mod_cast (show (1:ℤ)≤1+3*mass f by omega)
  have bound : (slabWidth f:ℝ)=8*k*((b:ℝ)+1) := by
    have h : 0≤8*(1+3*mass f)*(b+1) := mul_nonneg (by omega) (by omega)
    have iz : (slabWidth f:ℤ)=8*(1+3*mass f)*(b+1) := Int.toNat_of_nonneg h
    simpa [ke] using congrArg (fun z : ℤ => (z:ℝ)) iz
  have D' : Box d := fun i => (abs_of_nonneg (D.1 i)).trans_le (D.2 i)
  obtain ⟨y,hy,le,alt⟩ := support_representative (objective f) d D.1 ⟨j,by rw [one]; norm_num⟩ sg cop k c kp cp margin (coefficients _ D') x hx
  have dn : ‖d‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr D'
  have br : max 1 (8*k/c)≤(slabWidth f:ℝ) := by
    rw [bound]; apply max_le
    · have de : 1≤(b:ℝ)+1 := by exact_mod_cast (show (1:ℤ)≤b+1 by omega)
      nlinarith only [mul_le_mul kp de zero_le_one (by linarith : (0:ℝ)≤k)]
    · simp [c,one_div,div_eq_mul_inv]
  refine ⟨y,hy,le,?_⟩
  rcases alt with ⟨i,side⟩|⟨s,close⟩
  · have zb : 0≤ max 1 (8*k/c) := zero_le_one.trans (le_max_left ..)
    exact Or.inl ⟨i,by exact_mod_cast side.trans ((mul_le_of_le_one_right zb dn).trans br)⟩
  · exact Or.inr ⟨s,fun i => (close i).trans br⟩

theorem representative (f : Input 4) (d : V 4) (D : d∈box 4) (j : Fin 4) (one : d j=1)
    (face : ∃ z,d z=0) (sg : singular (objective f) d) (cop : ∀ v : V 4,(∀ i,0≤v i) → 0≤C f v)
    (ord : ∀ u : V 4,u∉Submodule.span ℝ {d} → 0 < P f u d)
    (x : Point 4) (hx : TernarySlices.nonneg x) :
    ∃ y : Point 4,TernarySlices.nonneg y ∧ evaluate (objective f) y≤evaluate (objective f) x ∧
      ∃ i,y i≤(slabWidth f:ℤ) := by
  obtain ⟨y,hy,le,alt⟩ := tube f d D j one sg cop ord x hx
  refine ⟨y,hy,le,?_⟩
  rcases alt with h|⟨s,close⟩
  · exact h
  · obtain ⟨i,zero⟩ := face
    have cut := close i
    rw [zero,mul_zero,sub_zero] at cut
    exact ⟨i,by exact_mod_cast (le_abs_self _).trans cut⟩

/-- The numerical slab may be large. A single occupied coordinate value
has only this many bits, linear in the integral chart input width. -/
def widthBits (S : ℕ) := let D := 2*36^8; (D+1)*(D+S+12)

theorem generic_bits (ι : Type) [Fintype ι] (M : ℤ) (m : 0≤M) (S : ℕ) (size : M≤(2:ℤ)^S) :
    (8*(1+3*M)*(CubicPencilHeight.cap ι (7+24*M)+1)).toNat≤2^((Fintype.card ι+1)*(Fintype.card ι+S+12)) := by
  let D := Fintype.card ι
  have one : 1≤(2:ℤ)^S := one_le_pow₀ (by decide)
  have fac : (D.factorial:ℤ) ≤ (2:ℤ)^(D*D) := by
    have d : D≤2^D := Nat.lt_two_pow_self.le
    exact_mod_cast D.factorial_le_pow.trans ((Nat.pow_le_pow_left d D).trans_eq (pow_mul 2 D D).symm)
  have h : 7+24*M≤(2:ℤ)^(S+5) := by rw [pow_add]; norm_num; omega
  have a : (3:ℤ)^D≤(2:ℤ)^(2*D) := by rw [pow_mul]; exact pow_le_pow_left₀ (by decide) (by decide) _
  have b : (7+24*M)^D≤(2:ℤ)^((S+5)*D) := by rw [pow_mul]; exact pow_le_pow_left₀ (by omega) h _
  let E := D*D+2*D+(S+5)*D
  have capB : CubicPencilHeight.cap ι (7+24*M)≤(2:ℤ)^E := by
    unfold CubicPencilHeight.cap
    apply (mul_le_mul (mul_le_mul fac a (by positivity) (by positivity)) b (pow_nonneg (by omega) _) (by positivity)).trans_eq
    dsimp [E]; rw [pow_add,pow_add]
  have big : 1≤(2:ℤ)^E := one_le_pow₀ (by decide)
  have cap1 : CubicPencilHeight.cap ι (7+24*M)+1≤(2:ℤ)^(E+1) := by rw [pow_succ]; omega
  have left : 8*(1+3*M)≤(2:ℤ)^(S+5) := by rw [pow_add]; norm_num; omega
  have pos : 0≤CubicPencilHeight.cap ι (7+24*M) := by unfold CubicPencilHeight.cap; positivity
  have prod := mul_le_mul left cap1 (by omega : 0≤CubicPencilHeight.cap ι (7+24*M)+1) (by positivity)
  have iz : ((8*(1+3*M)*(CubicPencilHeight.cap ι (7+24*M)+1)).toNat:ℤ)=8*(1+3*M)*(CubicPencilHeight.cap ι (7+24*M)+1) := Int.toNat_of_nonneg (mul_nonneg (by omega : 0≤8*(1+3*M)) (by omega : 0≤CubicPencilHeight.cap ι (7+24*M)+1))
  rw [←iz,←pow_add] at prod
  have exponent : S+5+(E+1)≤(D+1)*(D+S+12) := by change _≤(D+1)*(D+S+12); dsimp [E]; nlinarith
  exact_mod_cast prod.trans (pow_le_pow_right₀ (by decide) exponent)

theorem width_bits (f : Input 4) (S : ℕ) (size : mass f≤(2:ℤ)^S) :
    slabWidth f≤2^widthBits S := by
  let d := Fintype.card (CubicPenaltyPencil.I 8)
  have card (n : ℕ) : Fintype.card (CubicMomentRows.Id n)≤(CubicMomentRows.bound n+1)^n := by
    apply (Fintype.card_subtype_le _).trans; simp
  have upper (k : ℕ) : Fintype.card (CubicPenaltyPencil.I k)≤2*(CubicMomentRows.bound k+1)^k := by
    simp only [CubicPenaltyPencil.I,Fintype.card_sum,two_mul]; exact Nat.add_le_add (card k) (card k)
  have dim : d≤2*36^8 := upper 8
  have b := generic_bits (CubicPenaltyPencil.I 8) (mass f) (mass_nonneg f) S size
  change slabWidth f≤2^((d+1)*(d+S+12)) at b
  apply b.trans (Nat.pow_le_pow_right (by decide) _)
  exact Nat.mul_le_mul (Nat.add_le_add_right dim 1) (Nat.add_le_add_right (Nat.add_le_add_right dim S) 12)

end CubicOrdinarySlabHeight
