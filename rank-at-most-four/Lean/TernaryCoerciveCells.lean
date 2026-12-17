import TernaryCoercive
import OrthantRayTransfer

/-! Effective optimization on positive-leading recession cones of dimension
at most three, with no positivity requirement outside the actual cone. -/
namespace TernaryCoerciveCells
open CubicPolyhedra IntegerLineOptimizer RationalProjection OneRecessionDirection
open IntegerMonoidCover CubicOrthantReduction TernaryLeading

def linFac {n : ℕ} (x : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some j => x j

theorem leading_term {n : ℕ} (x : Fin n → ℝ) (i j k : Option (Fin n)) :
    monH (term i j k) x=linFac x i*linFac x j*linFac x k := by
  cases i <;> cases j <;> cases k <;> simp [monH,term,linFac]

noncomputable def linSum {n : ℕ} (x : Fin n → ℝ) (l : List (Factor n)) : ℝ :=
  (l.map fun t => (t.1:ℝ)*linFac x t.2).sum

theorem leading_append {n : ℕ} (f g : Objective n) (x : Fin n → ℝ) :
    form (f++g) x=form f x+form g x := by simp [form]

theorem leading_expand {n : ℕ} (c : ℚ) (x : Fin n → ℝ) (a b d : List (Factor n)) :
    form (expand3 c a b d) x = (c:ℝ)*linSum x a*linSum x b*linSum x d := by
  induction a with
  | nil => simp [expand3,form,linSum]
  | cons i a ih =>
    have row : form (b.flatMap (fun j => d.map fun k =>
        (c*i.1*j.1*k.1,term i.2 j.2 k.2))) x =
        (c:ℝ)*((i.1:ℝ)*linFac x i.2)*linSum x b*linSum x d := by
      clear ih
      induction b with
      | nil => simp [form,linSum]
      | cons j b ihb =>
        have inner : form (d.map fun k => (c*i.1*j.1*k.1,term i.2 j.2 k.2)) x =
            (c:ℝ)*((i.1:ℝ)*linFac x i.2)*((j.1:ℝ)*linFac x j.2)*linSum x d := by
          clear ihb
          induction d with
          | nil => simp [form,linSum]
          | cons k d ihd =>
            simp only [form,linSum,List.map_cons,List.map_map,Function.comp_def,List.sum_cons] at ihd ⊢
            rw [ihd,leading_term]; push_cast; ring
        rw [List.flatMap_cons,leading_append,inner,ihb]
        simp only [linSum,List.map_cons,List.sum_cons]; ring
    rw [expand3,List.flatMap_cons,leading_append,row]
    change _+form (expand3 c a b d) x=_
    rw [ih]; simp only [linSum,List.map_cons,List.sum_cons]; ring

theorem leading_factors {n : ℕ} (c : Cell n) (x : Fin c.rays.length → ℝ) (i : Fin n) :
    linSum x (factors c i)=OrthantRayTransfer.linear c x i := by
  simp [linSum,factors,linFac,OrthantRayTransfer.linear,Finset.sum_apply,vector_get,
    realVec,← List.ofFn_eq_map,List.sum_ofFn,Function.comp_def,mul_comm]

theorem leading_pullback {n : ℕ} (c : Cell n) (f : Objective n) (x : Fin c.rays.length → ℝ) :
    form (pullback c f) x=form f (OrthantRayTransfer.linear c x) := by
  induction f with
  | nil => simp [pullback,form]
  | cons t ts ih =>
    obtain ⟨q,m⟩ := t
    change form (expandTerm c q m++pullback c ts) x = (q:ℝ)*monH m _+form ts _
    rw [leading_append,ih]
    congr 1
    cases m with
    | constant => simp [expandTerm,form,monH]
    | _ => simp only [expandTerm,leading_expand,leading_factors,monH,mul_assoc] <;> simp [unitFactor,linSum,linFac]

def onCone {n : ℕ} (f : Objective n) (A : TernarySlices.HPoly n) :=
  ∀ x∈realRecession A, x≠0 → 0<form f x

def Ready : (k : ℕ) → Objective k → Prop
  | 3,f => TernaryCoercive.Regular f
  | k,_ => k≤2

def localRun : (k : ℕ) → (f : Objective k) → Ready k f → Answer (Fin k → ℕ)
  | 3,f,h => transport TernaryQuadratic.toNatPoint (TernaryCoercive.solve f h)
  | k,f,_ => TernaryQuadratic.binaryRun k f

theorem ready_correct (k : ℕ) (f : Objective k) (h : Ready k f) :
    Correct (fun z => evaluate f (intPoint z)) (fun _ => True) (localRun k f h) := by
  match k with
  | 0 | 1 | 2 => exact TernaryQuadratic.binaryRun_correct _ (by decide) f
  | 3 => exact TernaryQuadratic.toNat_correct _ (TernaryCoercive.solve_correct _ h)
  | k+4 => exact False.elim (by change k+4≤2 at h; omega)

theorem cone_ready {n : ℕ} (A : TernarySlices.HPoly n) (f : Objective n)
    (hr : rank A ≤ 3) (hp : onCone f A) (c : Cell n) (hc : c∈cover A) :
    Ready c.rays.length (pullback c f) := by
  have hk := ((cover_correct A).1 c hc).2.2.2.trans hr
  have hs : ∀ x,face x → 0<form (pullback c f) x := by
    intro x hx
    have hn : x≠0 := by rintro rfl; obtain ⟨i,hi⟩ := hx.2; simp at hi
    rw [leading_pullback]
    exact hp _ (OrthantRayTransfer.linear_recession A c hc (fun i => (hx.1 i).1))
      (OrthantRayTransfer.linear_ne_zero c ((cover_correct A).1 c hc).2.2.1 hn)
  have aux (k : ℕ) (g : Objective k) (hh : k ≤ 3) (hg : ∀ x,face x → 0<form g x) : Ready k g := by
    match k with
    | 0 | 1 | 2 => simp [Ready]
    | 3 => exact Or.inl hg
    | k+4 => omega
  exact aux _ _ hk hs

def collection {n : ℕ} (f : Objective n) : (cs : List (Cell n)) →
    (∀ c∈cs,Ready c.rays.length (pullback c f)) → Answer (Point n)
  | [],_ => .empty
  | c::cs,h => merge (evaluate f)
    (transport (param c.anchor c.rays) (localRun _ _ (h c List.mem_cons_self)))
    (collection f cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem collection_correct {n : ℕ} (f : Objective n) (cs : List (Cell n)) (h) :
    Correct (evaluate f) (fun x => ∃ c∈cs,c.contains x) (collection f cs h) := by
  induction cs with
  | nil => simp [collection,Correct]
  | cons c cs ih =>
    let hc := h c List.mem_cons_self
    have hl : Correct (evaluate f) (fun x => c.contains x)
        (transport (param c.anchor c.rays) (localRun _ _ hc)) := by
      apply transport_correct (D:=fun _ => True)
      · simpa only [pullback_eval] using ready_correct _ _ hc
      · intro x; simp [Cell.contains]
    convert merge_correct hl (ih (fun d hd => h d (List.mem_cons_of_mem _ hd))) using 2
    simp [List.mem_cons,or_and_right,exists_or]

def solve {n : ℕ} (f : Objective n) (A : TernarySlices.HPoly n) (hr : rank A ≤ 3) (hp : onCone f A) :=
  collection f (cover A) (cone_ready A f hr hp)

theorem solve_correct {n : ℕ} (f : Objective n) (A : TernarySlices.HPoly n)
    (hr : rank A ≤ 3) (hp : onCone f A) :
    Correct (evaluate f) (fun x => inPoly A (rational x)) (solve f A hr hp) := by
  simpa only [solve,← (cover_correct A).2] using collection_correct f (cover A) (cone_ready A f hr hp)

attribute [irreducible] solve

end TernaryCoerciveCells
