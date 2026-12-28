import Squares.IntegerFrame

/-! A coset of any integer submodule, or a half-line of distinct cosets. -/
noncomputable section
namespace Squares.One.Lattice
open Set Polynomial Cubic
variable {I : Type} [Fintype I] {f : MvPolynomial I ℤ}

theorem coset (hf : f.totalDegree ≤ 3) (S : Submodule ℤ (I → ℤ)) (o : I → ℤ) :
    Resolved {z | z-o ∈ S} (fun z => MvPolynomial.eval z f) := by
  obtain ⟨n,B,inj,range⟩ := basis S
  let D := domain (Fin n) {(0,0)}
  have eq : {z | z-o ∈ S} = frame o 0 0 B '' D := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw⟩ := (range (z-o)).mp hz
      refine ⟨join 0 0 w,rfl,?_⟩
      simp only [frame,join,smul_zero,add_zero,hw]
      abel
    rintro ⟨u,_,rfl⟩
    apply (range _).mpr
    refine ⟨fun i => u (.free i),?_⟩
    simp only [frame,smul_zero,add_zero]
    abel
  have faith : Faithful D (frame o 0 0 B) := by
    intro v hv a b h
    have eq (k : ℤ) (hk : 0 ≤ k) : (eval k (v .x),eval k (v .t)) = (0,0) := hv k hk
    have hx := fixed_coord (p := v .x) (a := 0) (fun k hk => congrArg Prod.fst (eq k hk))
    have ht := fixed_coord (p := v .t) (a := 0) (fun k hk => congrArg Prod.snd (eq k hk))
    simp only [frame,smul_zero,add_zero,add_right_inj] at h
    funext i
    cases i with
    | x => exact (hx a).trans (hx b).symm
    | t => exact (ht a).trans (ht b).symm
    | free i => exact congrFun (inj h) i
  rw [eq]
  exact push hf (frame_affine o 0 0 B) faith (fun _ h => Cubic.point h 0 0)

theorem whole (hf : f.totalDegree ≤ 3) :
    Resolved univ (fun z => MvPolynomial.eval z f) := by
  simpa using coset hf ⊤ 0

theorem level (hf : f.totalDegree ≤ 3) {M : Type} [AddCommGroup M] [Module ℤ M]
    (L : (I → ℤ) →ₗ[ℤ] M) (y : M) :
    Resolved {z | L z = y} (fun z => MvPolynomial.eval z f) := by
  by_cases e : ∃ o, L o = y
  · obtain ⟨o,rfl⟩ := e
    have eq : {z | L z = L o} = {z | z-o ∈ L.ker} := by
      ext z
      simp [sub_eq_zero]
    rw [eq]
    exact coset hf _ _
  have eq : {z | L z = y} = ∅ := eq_empty_of_forall_notMem (fun z hz => e ⟨z,hz⟩)
  rw [eq]
  exact Resolved.empty _

theorem levels (hf : f.totalDegree ≤ 3) {M : Type} [AddCommGroup M] [Module ℤ M]
    (L : (I → ℤ) →ₗ[ℤ] M) {D : Set (I → ℤ)} (fin : (L '' D).Finite)
    (sat : ∀ x ∈ D, ∀ y, L y = L x → y ∈ D) :
    Resolved D (fun z => MvPolynomial.eval z f) := by
  have eq : D = ⋃ a ∈ L '' D, {z | L z = a} := by
    ext z
    constructor
    · exact fun h => mem_biUnion (mem_image_of_mem L h) rfl
    intro h
    obtain ⟨_,⟨x,hx,rfl⟩,hz⟩ := mem_iUnion₂.mp h
    exact sat x hx z hz
  have ans := Resolved.biUnion fin (fun a => {z | L z = a}) (fun a _ => level hf L a)
  rwa [← eq] at ans

theorem halfline (hf : f.totalDegree ≤ 3) (L : (I → ℤ) →ₗ[ℤ] ℚ) (u : I → ℤ)
    (hn : L u ≠ 0) (b : ℤ) :
    Resolved {z | ∃ k ≥ b, L z = (k : ℚ)*L u} (fun z => MvPolynomial.eval z f) := by
  obtain ⟨n,B,inj,range⟩ := basis L.ker
  let D := domain (Fin n) (Sheet.column (C b) 0)
  let g := frame 0 0 u B
  have price (w : Var (Fin n) → ℤ) : L (g w) = (w .t : ℚ) * L u := by
    have e : L (B (fun i => w (.free i))) = 0 := (range _).mpr ⟨_,rfl⟩
    simp only [g,frame,map_add,map_smul,e,smul_zero,add_zero,zero_add]
    simp
  have eq : {z | ∃ k ≥ b, L z = (k : ℚ)*L u} = g '' D := by
    ext z
    constructor
    · rintro ⟨k,hk,hz⟩
      have diff : z-k • u ∈ L.ker := by
        rw [LinearMap.mem_ker,map_sub,map_smul,hz]
        simp
      obtain ⟨w,hw⟩ := (range _).mp diff
      refine ⟨join 0 k w,⟨by simp [Sheet.epi,join,hk],rfl⟩,?_⟩
      simp only [g,frame,join,smul_zero,zero_add,hw]
      abel
    rintro ⟨v,hv,rfl⟩
    have low : eval (v .x) (C b) ≤ v .t := hv.1
    exact ⟨_,by simpa using low,price v⟩
  have faith : Faithful D g := by
    intro v hv a c h
    have hx := fixed_coord (p := v .x) (a := 0) (fun k hk => (hv k hk).2)
    have ht : evalVec a v .t = evalVec c v .t := by
      have k := congrArg L h
      rw [price,price] at k
      exact_mod_cast mul_right_cancel₀ hn k
    simp only [g,frame,ht,add_right_inj,smul_zero,zero_add] at h
    funext i
    cases i with
    | x => exact (hx a).trans (hx c).symm
    | t => exact ht
    | free i => exact congrFun (inj h) i
  rw [eq]
  exact push hf (frame_affine 0 0 u B) faith (fun _ h => Cubic.vertical h 0 b)

end Squares.One.Lattice
