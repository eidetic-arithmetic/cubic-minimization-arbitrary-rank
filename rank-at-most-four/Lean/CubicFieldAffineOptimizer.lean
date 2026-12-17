import CubicFieldPerturbation

/-! The full rational span of a cubic field axis and the total algorithm for
every rational affine perturbation of a translated norm in the chart. -/
namespace CubicFieldAffineOptimizer
open CubicPolyhedra IntegerLineOptimizer NumberField CubicFieldNormChart CubicFieldPerturbation
open CubicFieldExpansion TernaryAffineDescent TernaryUnitDescent TernarySlices TernaryLeading
open Filter Topology IntegralUnitPeriod OneRecessionDirection
open scoped NumberField

def realMap (B : Mat 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := realImage B
  map_add' x y := by ext; simp [realImage,mul_add,Finset.sum_add_distrib]
  map_smul' a x := real_smul B a x

theorem transverse_decay {g : Objective 3} {d : Fin 3 → ℝ} (E : Expansion g d)
    (w : Weights) (hw : linearR w d=0) (v : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ => linearR w (realImage (E.B^n) v)) atTop (𝓝 0) := by
  let M := E.M
  let k := (M v).1/(M d).1
  let y := v-k • d
  have h₁ : (M y).1=0 := by
    simp only [y,k,map_sub,map_smul,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    rw [div_mul_cancel₀ _ (show (M d).1≠0 from ne_of_gt E.axis_pos),sub_self]
  have hlim : Tendsto (fun n : ℕ => realImage (E.B^n) y) atTop (𝓝 0) := by
    apply (LinearMap.isClosedEmbedding_of_injective (f:=M) (LinearMap.ker_eq_bot.mpr E.injective)).tendsto_nhds_iff.mpr
    simp only [Function.comp_def,power_action M E.B E.a E.t E.transform,map_zero,h₁,mul_zero]
    apply tendsto_const_nhds.prodMk_nhds
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one E.complex_contract).mul_const ((M y).2)
  have haxis (n : ℕ) : realImage (E.B^n) d=E.a^n • d := by
    apply E.injective; rw [power_action E.M E.B E.a E.t E.transform,map_smul]
    apply Prod.ext
    · rfl
    · simp [E.axis_zero]
  have he (n : ℕ) : linearR w (realImage (E.B^n) y)=linearR w (realImage (E.B^n) v) := by
    change linearR w (realMap (E.B^n) (v-k • d))=_
    rw [map_sub,map_smul]
    change linearR w (realImage (E.B^n) v-k • realImage (E.B^n) d)=_
    rw [haxis]
    have sub (x z : Fin 3 → ℝ) : linearR w (x-z)=linearR w x-linearR w z := by
      simp [linearR,mul_sub,Finset.sum_sub_distrib]
    rw [sub,real_scale,real_scale,hw]; ring
  have cont : Continuous (linearR w) := by unfold linearR; fun_prop
  simpa only [Function.comp_def,he,show linearR w 0=0 by simp [linearR]] using (cont.tendsto 0).comp hlim

theorem full_span {g : Objective 3} {d : Fin 3 → ℝ} (E : Expansion g d) (w : Weights)
    (hw : linearR w d=0) : w=0 := by
  let W := integral w
  let D := denominator w
  have hclear (x : Fin 3 → ℝ) : linearR (rational W) x=(D:ℝ)*linearR w x := by
    simp only [linearR,rational,Rat.cast_intCast,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hh : ((W i):ℝ)=(w i:ℝ)*(D:ℝ) := by exact_mod_cast integral_eq w i
    rw [hh]; ring
  have hW : linearR (rational W) d=0 := by rw [hclear,hw,mul_zero]
  have vanish (j : Fin 3) : ∀ᶠ n : ℕ in atTop,(∑ i,W i*(E.B^n) i j)=0 := by
    have he (n : ℕ) : linearR (rational W) (realImage (E.B^n) (coord j))=((∑ i,W i*(E.B^n) i j:ℤ):ℝ) := by
      simp [linearR,rational,column_image]
    have hv := transverse_decay E (rational W) hW (coord j)
    filter_upwards [hv.eventually_const_lt (show (-1:ℝ)<0 by norm_num),hv.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hl hu
    simp only [he] at hl hu
    have lo : (-1:ℤ)<∑ i,W i*(E.B^n) i j := by exact_mod_cast hl
    have up : (∑ i,W i*(E.B^n) i j)<(1:ℤ) := by exact_mod_cast hu
    omega
  obtain ⟨n,hn⟩ := (Filter.eventually_all.2 vanish).exists
  let L := realMap (E.B^n)
  have hinj : Function.Injective L := by
    intro x y hxy
    have hh := congrArg E.M hxy
    change E.M (realImage (E.B^n) x)=E.M (realImage (E.B^n) y) at hh
    rw [power_action E.M E.B E.a E.t E.transform,power_action E.M E.B E.a E.t E.transform] at hh
    apply E.injective; apply Prod.ext
    · exact mul_left_cancel₀ (pow_ne_zero n (ne_of_gt (lt_trans zero_lt_one E.real_expand))) (congrArg Prod.fst hh)
    · exact mul_left_cancel₀ (pow_ne_zero n E.nonzero) (congrArg Prod.snd hh)
  have zero (v : Fin 3 → ℝ) : linearR (rational W) (L v)=0 := by
    have he : linearR (rational W) (L v)=∑ j,(∑ i,(W i:ℝ)*((E.B^n) i j:ℝ))*v j := by
      simp [L,realMap,linearR,realImage,rational,Fin.sum_univ_three]; ring
    rw [he]; apply Finset.sum_eq_zero; intro j _
    have hh : (∑ i,(W i:ℝ)*((E.B^n) i j:ℝ))=0 := by exact_mod_cast hn j
    rw [hh,zero_mul]
  funext j; change w j=0
  by_contra hj
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hinj (coord j)
  have hh := zero v; rw [hv] at hh
  have hh' : W j=0 := by simpa [linearR,coord,rational,mul_ite] using hh
  exact integral_ne hj hh'

variable {K : Type*} [Field K] [NumberField K]

theorem axis_coords (g : Objective 3) (c : Chart K g) {d : Fin 3 → ℝ}
    (hn : ∀ i,0≤d i) (hne : d≠0) (hz : form g d≤0) :
    0<obs c.basis c.realPlace (realImage c.lattice d) ∧ obs c.basis c.complexPlace (realImage c.lattice d)=0 := by
  have hs : 0<obs c.basis c.realPlace (realImage c.lattice d) := by
    rw [real_weights]
    obtain ⟨j,hj⟩ : ∃ j,d j≠0 := by by_contra! hh; exact hne (funext hh)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hn i) (c.positive i).le)
      ⟨j,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hn j) hj.symm) (c.positive j)⟩
  refine ⟨hs,Complex.normSq_eq_zero.mp ?_⟩
  rw [c.leading] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (mul_pos (by exact_mod_cast c.scale_pos) hs)) (Complex.normSq_nonneg _)

theorem same_axis (g : Objective 3) (c : Chart K g) {d x : Fin 3 → ℝ}
    (hd : ∀ i,0≤d i) (hnd : d≠0) (hzd : form g d≤0)
    (hx : ∀ i,0≤x i) (hnx : x≠0) (hzx : form g x≤0) : ∃ k : ℝ,0<k ∧ x=k • d := by
  obtain ⟨sd,td⟩ := axis_coords g c hd hnd hzd
  obtain ⟨sx,tx⟩ := axis_coords g c hx hnx hzx
  let k := obs c.basis c.realPlace (realImage c.lattice x)/obs c.basis c.realPlace (realImage c.lattice d)
  refine ⟨k,div_pos sx sd,c.separates ?_⟩
  dsimp only; rw [real_smul]; apply Prod.ext
  · change _=obs _ _ (k • realImage _ d)
    rw [obs_smul]; change _=k*_; field_simp [k,ne_of_gt sd]
  · change _=obs _ _ (k • realImage _ d)
    rw [obs_smul,tx,td,mul_zero]

abbrev Trial := Sum TernaryUnitSearch.Trial (Sum TernaryAffineDescent.Trial EscapeTrial)
def pass (f : Objective 3) : Trial → Prop
  | .inl u => TernaryUnitSearch.accepted f u=true
  | .inr (.inl u) => TernaryAffineDescent.accept f u=true
  | .inr (.inr u) => escapes f u
instance (f : Objective 3) (u : Trial) : Decidable (pass f u) := by
  rcases u with u|u|u <;> unfold pass <;> infer_instance

def run (f : Objective 3) : (u : Trial) → pass f u → Answer (Point 3)
  | .inl u,h => TernaryUnitSearch.result f u h
  | .inr (.inl u),h => TernaryAffineDescent.result f u h
  | .inr (.inr _),_ => .unbounded

theorem run_correct (f : Objective 3) (u : Trial) (h : pass f u) :
    Correct (evaluate f) nonneg (run f u h) := by
  rcases u with u|u|u
  · exact TernaryUnitSearch.result_correct f u h 
  · exact TernaryAffineDescent.result_correct f u h 
  · exact TernaryFieldEscape.unbounded h

theorem terminates (g : Objective 3) (w : Weights) (b : ℚ) (c : Chart K g)
    (hd : InfinitePlace.mk c.complexPlace≠InfinitePlace.mk (Complex.ofRealHom.comp c.realPlace)) :
    ∃ u,pass (perturbed g w b) u := by
  let f := perturbed g w b
  have positive (hp : positiveChange g w) : ∃ u,pass f u := by
    obtain ⟨z,hz⟩ := TernaryAffineDescent.terminates f (hasChange_of_chart g w b c hp)
    exact ⟨.inr (.inl z),hz⟩
  by_cases hex : ∃ d : Fin 3 → ℝ,(∀ i,0≤d i) ∧ d≠0 ∧ form g d≤0
  · obtain ⟨d,hn,hne,hz⟩ := hex
    rcases lt_trichotomy (linearR w d) 0 with hm|he|hp
    · obtain ⟨z,h⟩ := field_escape g w b c hd hn hne hz hm
      exact ⟨.inr (.inr z),h⟩
    · obtain ⟨E⟩ := field_expansion g c hd hn hne hz
      have hw := full_span E w he
      subst w
      let c' : Chart K (perturbed g 0 b) := { c with
        constant := c.constant+b
        value := fun x => by rw [perturb_value,c.value]; simp [RationalProjection.dot]; ring
        leading := fun x => (perturb_leading g 0 b x).trans (c.leading x) }
      obtain ⟨z,h⟩ := TernaryUnitSearch.exists_trial _ (has_symmetry _ c')
      exact ⟨.inl z,h⟩
    · apply positive
      intro x hx hn' hz'
      obtain ⟨k,hk,rfl⟩ := same_axis g c hn hne hz hx hn' hz'
      rw [real_scale]; exact mul_pos hk hp
  · exact positive (fun d hn hne hz => False.elim (hex ⟨d,hn,hne,hz⟩))

/-- A sparse input is enough to run the search. The signature and norm
presentation enter only its termination proof. -/
def solve (f : Objective 3) (h : ∃ u,pass f u) :=
  run f _ (Encodable.choose_spec h)

theorem solve_correct (f : Objective 3) (h : ∃ u,pass f u) :
    Correct (evaluate f) nonneg (solve f h) := run_correct ..

end CubicFieldAffineOptimizer
