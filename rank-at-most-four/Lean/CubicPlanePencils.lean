import CubicGaloisDescent

namespace CubicPlanePencils
open CubicPolyhedra CubicSingularJoins CubicGaloisDescent
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
local notation "dim" => Module.finrank K
private theorem equal_line {U V : Submodule K (Vec n K)} (h : U≤V) (hu : 1≤dim U) (hv : dim V≤1) : U=V :=
  Submodule.eq_of_le_of_finrank_le h (by omega)

theorem concurrency {ι : Type*} [Nonempty ι] (P : ι → Submodule K (Vec n K))
    (dims : ∀ i,dim (P i)=2) (meet : ∀ i j,1≤dim (P i⊓P j : Submodule K (Vec n K)))
    (wide : 4≤dim (⨆ i,P i : Submodule K (Vec n K))) :
    ∃ L : Submodule K (Vec n K),dim L=1 ∧ ∀ i,L≤P i := by
  classical
  let i : ι := Classical.choice inferInstance
  obtain ⟨j,ne⟩ : ∃ j, P j≠P i := by
    by_contra! h
    have le : dim (iSup P : Submodule K (Vec n K))≤dim (P i) := Submodule.finrank_mono (iSup_le (fun j => (h j).le))
    change 4≤dim (iSup P : Submodule K (Vec n K)) at wide
    rw [dims] at le; omega
  let J := P i⊔P j
  let L := P i⊓P j
  have ld : dim L=1 := by
    have m := meet i j
    have le : L≤P i := inf_le_left
    have lt : L<P i := lt_of_le_of_ne le (by
      intro eq
      have z : P i≤P j := eq ▸ (show L≤P j from inf_le_right)
      exact ne (Submodule.eq_of_le_of_finrank_le z (by rw [dims,dims])).symm)
    have u := Submodule.finrank_lt_finrank_of_lt lt
    change 1≤dim L at m
    rw [dims] at u; omega
  have jd : dim J=3 := by
    have sum := Submodule.finrank_sup_add_finrank_inf_eq (P i) (P j)
    change dim J+dim L=_ at sum; rw [dims,dims,ld] at sum; omega
  have outside (k) (hk : ¬P k≤J) : P k⊓J=L := by
    have strict : P k⊓J<P k := lt_of_le_of_ne inf_le_left (fun eq => hk (eq ▸ inf_le_right))
    have few := Submodule.finrank_lt_finrank_of_lt strict
    rw [dims] at few
    have ei : P k⊓P i=P k⊓J := equal_line (inf_le_inf_left _ le_sup_left) (meet k i) (by omega)
    have ej : P k⊓P j=P k⊓J := equal_line (inf_le_inf_left _ le_sup_right) (meet k j) (by omega)
    have sub : P k⊓J≤L := le_inf (ei ▸ inf_le_right) (ej ▸ inf_le_right)
    exact equal_line sub (ei ▸ meet k i) ld.le
  obtain ⟨k,ext⟩ : ∃ k,¬P k≤J := by
    apply Classical.byContradiction
    intro bad
    have h (t : ι) : P t≤J := Classical.byContradiction (fun no => bad ⟨t,no⟩)
    have hh : dim (iSup P : Submodule K (Vec n K))≤dim J := Submodule.finrank_mono (iSup_le h)
    change 4≤dim (iSup P : Submodule K (Vec n K)) at wide; omega
  refine ⟨L,ld,fun t => ?_⟩
  by_cases ht : P t≤J
  · have overlap : P k⊓P t≤L := (outside k ext) ▸ (inf_le_inf_left _ ht)
    exact (equal_line overlap (meet k t) ld.le) ▸ inf_le_right
  · exact (outside t ht) ▸ inf_le_left

def cross (f : Objective n) (v z u : Vec n K) := polar f castQ (v+u) z-polar f castQ v z-polar f castQ u z
private theorem cross_laws (f : Objective n) (v z u w : Vec n K) (c : K) :
    cross f v z (u+w)=cross f v z u+cross f v z w ∧
    cross f v z (c • u)=c*cross f v z u ∧ cross f v u u=2*polar f castQ u v := by
  induction f with
  | nil => simp [cross,polar,tri]
  | cons p ps ih =>
    let term (u v : Vec n K) := atom v u u p.2+atom u v u p.2+atom u u v p.2
    have exp (x d : Vec n K) : polar (p::ps) castQ x d=(p.1:K)*term x d+polar ps castQ x d := by
      unfold polar term; simp only [tri,List.map_cons,List.sum_cons,castQ]; ring
    simp only [cross] at ih ⊢
    simp only [exp]
    rcases ih with ⟨i,j,k⟩
    cases ep : p.2 <;> simp [term,ep,atom,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
      constructor <;> first | linear_combination i | (constructor <;> first | linear_combination j | linear_combination k)
theorem common_radical {ι : Type*} (P : ι → Submodule K (Vec n K)) (f : Objective n)
    (h : ∀ i x,x∈P i → singular f x) (span : ⨆ i,P i=⊤) (v : Vec n K) (hv : ∀ i,v∈P i) :
    ∀ x,polar f castQ x v=0 := by
  intro x
  let l : Vec n K →ₗ[K] K :=
    { toFun := cross f v x
      map_add' := fun u w => (cross_laws f v x u w 0).1
      map_smul' := fun c u => (cross_laws f v x u u c).2.1 }
  have zero : (⨆ i,P i)≤LinearMap.ker l := by
    apply iSup_le; intro i u hu
    change cross f v x u=0
    simp [cross,h i _ ((P i).add_mem (hv i) hu) x,h i v (hv i) x,h i u hu x]
  have hx : x∈(⨆ i,P i) := span ▸ Submodule.mem_top
  have hz : cross f v x x=0 := zero hx
  have q := (cross_laws f v x x x 0).2.2; linear_combination (hz-q)/2

theorem rank_five_radical {ι : Type*} [Nonempty ι] (P : ι → Submodule K (Vec 5 K))
    (f : Objective 5) (h : ∀ i x,x∈P i → singular f x) (hir : Irreducible (leading f : Poly 5 K))
    (dims : ∀ i,dim (P i)=2) (span : ⨆ i,P i=⊤) :
    ∃ v : Vec 5 K,v≠0 ∧ ∀ x,polar f castQ x v=0 := by
  have meet (i j) := rank_five f (P i) (P j) (h i) (h j) hir (dims i).ge (dims j).ge
  obtain ⟨L,ld,hL⟩ := concurrency P dims meet (by rw [span]; simp [Vec])
  have nt : L≠⊥ := by intro e; rw [e,finrank_bot] at ld; contradiction
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nt
  exact ⟨v,hn,common_radical P f h span v (fun i => hL i hv)⟩
end CubicPlanePencils

open Lean Elab Command in
run_cmd do
  let claims : List Name := [`CubicPlanePencils.concurrency,
    `CubicPlanePencils.common_radical,
    `CubicPlanePencils.rank_five_radical]
  let env ← getEnv
  for k in claims do unless env.contains k do throwError "missing {k}"
  let (_, state) := ((claims.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Verified {claims.length} declarations and their transitive axioms."
