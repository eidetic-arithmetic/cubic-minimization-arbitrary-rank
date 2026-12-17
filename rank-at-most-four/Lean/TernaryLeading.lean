import TernaryQuadratic

/-! Strictly positive ternary leading forms admit finite rational grid
certificates. Both the certificate and the minimum use rational arithmetic. -/
namespace TernaryLeading
open CubicPolyhedra IntegerLineOptimizer TernarySlices

def mass {n : ℕ} (f : Objective n) : ℚ := (f.map (fun t => |t.1|)).sum

theorem mass_nonneg {n : ℕ} (f : Objective n) : 0 ≤ mass f := by
  induction f with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (abs_nonneg _) ih

def monH {n : ℕ} (m : Monomial n) (x : Fin n → ℝ) : ℝ :=
  match m with
  | .cubic i j k => x i*x j*x k
  | _ => 0

noncomputable def form {n : ℕ} (f : Objective n) (x : Fin n → ℝ) : ℝ :=
  (f.map fun t => (t.1:ℝ)*monH t.2 x).sum

theorem form_cont {n : ℕ} (f : Objective n) : Continuous (form f) := by
  induction f with
  | nil => exact continuous_const
  | cons t ts ih =>
    change Continuous fun x => (t.1:ℝ)*monH t.2 x+form ts x
    apply Continuous.add _ ih
    apply Continuous.mul continuous_const
    rcases t with ⟨c,m⟩
    cases m with
    | cubic i j k => exact ((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply k)
    | _ => exact continuous_const

theorem form_scale {n : ℕ} (f : Objective n) (x : Fin n → ℝ) (r : ℝ) :
    form f (fun i => r*x i)=r^3*form f x := by
  induction f with
  | nil => simp [form]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change (c:ℝ)*monH m _+form ts _=r^3*((c:ℝ)*monH m x+form ts x)
    rw [ih]; cases m <;> simp [monH] <;> ring

def lead {n : ℕ} (f : Objective n) (x : Point n) : ℚ := (onLine f 0 x).a

theorem lead_eq {n : ℕ} (f : Objective n) (x : Point n) :
    (lead f x:ℝ)=form f (fun i => x i) := by
  induction f with
  | nil => simp [lead,onLine,form]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    change ((c*(m.onLine 0 x).a+lead ts x:ℚ):ℝ)= (c:ℝ)*monH m _+form ts _
    rw [Rat.cast_add,Rat.cast_mul,ih]
    cases m <;> simp [Monomial.onLine,monH]

def cube {n : ℕ} (x : Fin n → ℝ) := ∀ i,0 ≤ x i ∧ x i ≤ 1
def face {n : ℕ} (x : Fin n → ℝ) := cube x ∧ ∃ i,x i=1

theorem prod_diff {a b c d e f h : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (had : |a-d| ≤ h) (hbe : |b-e| ≤ h) (hcf : |c-f| ≤ h) :
    |a*b*c-d*e*f| ≤ 3*h := by
  have aux {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ h) : |u*v| ≤ h := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (by simpa using hv)
  have h₁ := aux ha (aux hb hcf)
  have h₂ := aux ha (aux hf hbe)
  have h₃ := aux he (aux hf had)
  rw [show a*b*c-d*e*f=a*(b*(c-f))+a*(f*(b-e))+e*(f*(a-d)) by ring]
  exact (abs_add_le ..).trans (by linarith [abs_add_le (a*(b*(c-f))) (a*(f*(b-e)))])

theorem form_lip {n : ℕ} (f : Objective n) {x y : Fin n → ℝ} {h : ℝ}
    (hx : cube x) (hy : cube y) (hh : 0 ≤ h) (hd : ∀ i, |x i-y i| ≤ h) :
    |form f x-form f y| ≤ 3*(mass f:ℝ)*h := by
  have ax (i) : |x i| ≤ 1 := by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
  have ay (i) : |y i| ≤ 1 := by rw [abs_of_nonneg (hy i).1]; exact (hy i).2
  induction f with
  | nil => simp [form,mass]
  | cons t ts ih =>
    obtain ⟨c,m⟩ := t
    have hm : |monH m x-monH m y| ≤ 3*h := by
      cases m with
      | cubic i j k => exact prod_diff (ax i) (ax j) (ay j) (ay k) (hd i) (hd j) (hd k)
      | _ => simp [monH]; linarith
    change |(c:ℝ)*monH m x+form ts x-((c:ℝ)*monH m y+form ts y)| ≤ 3*((|c|+mass ts:ℚ):ℝ)*h
    rw [show (c:ℝ)*monH m x+form ts x-((c:ℝ)*monH m y+form ts y)=
      (c:ℝ)*(monH m x-monH m y)+(form ts x-form ts y) by ring]
    calc
      _ ≤ |(c:ℝ)*(monH m x-monH m y)|+|form ts x-form ts y| := abs_add_le .. 
      _ ≤ |(c:ℝ)| * (3*h)+3*(mass ts:ℝ)*h := by
        rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) ih
      _ = _ := by push_cast; ring

abbrev Grid (D : ℕ) := Fin 3 → Fin (D+1)
def raw {D : ℕ} (u : Grid D) : Point 3 := fun i => (u i).val
noncomputable def rescale {D : ℕ} (u : Grid D) : Fin 3 → ℝ := fun i => (u i).val/(D:ℝ)
def gridCheck (f : Objective 3) (D : ℕ) : Bool :=
  decide (D>0 ∧ ∀ u : Grid D, (∃ i,(u i).val=D) →
    (3*mass f+1)*(D:ℚ)^2 ≤ lead f (raw u))

theorem rescale_face {D : ℕ} (hD : 0<D) (u : Grid D) (hu : ∃ i,(u i).val=D) :
    face (rescale u) := by
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  refine ⟨fun i => ⟨by dsimp [rescale]; positivity,(div_le_one hd).2 (by exact_mod_cast Nat.le_of_lt_succ (u i).isLt)⟩,?_⟩
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,by simp [rescale,hi,ne_of_gt hd]⟩

theorem grid_value (f : Objective 3) {D : ℕ} (hD : 0<D) (u : Grid D) :
    (lead f (raw u):ℝ)=(D:ℝ)^3*form f (rescale u) := by
  rw [lead_eq,← form_scale]
  congr 1; funext i; simp only [raw,rescale,Int.cast_natCast]; field_simp [ne_of_gt (show 0<(D:ℝ) by exact_mod_cast hD)]

theorem grid_round {D : ℕ} (hD : 0<D) {x : Fin 3 → ℝ} (hx : face x) :
    ∃ u : Grid D,(∃ i,(u i).val=D) ∧ ∀ i, |x i-rescale u i| ≤ 1/(D:ℝ) := by
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  let u : Grid D := fun i => ⟨⌊(D:ℝ)*x i⌋₊,by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ⌊(D:ℝ)⌋₊ := Nat.floor_mono (by nlinarith [(hx.1 i).2])
      _ = _ := Nat.floor_natCast D⟩
  obtain ⟨j,hj⟩ := hx.2
  refine ⟨u,⟨j,by simp [u,hj]⟩,fun i => ?_⟩
  have hlo := Nat.floor_le (mul_nonneg hd.le (hx.1 i).1)
  have hhi := Nat.lt_floor_add_one ((D:ℝ)*x i)
  change |x i-(⌊(D:ℝ)*x i⌋₊:ℝ)/D| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).2 (by linarith)))]
  rw [sub_div' (ne_of_gt hd),div_le_div_iff_of_pos_right hd]; linarith

theorem grid_margin (f : Objective 3) {D : ℕ} (h : gridCheck f D=true)
    {x : Fin 3 → ℝ} (hx : face x) : 1/(D:ℝ) ≤ form f x := by
  obtain ⟨hD,hs⟩ := of_decide_eq_true h
  obtain ⟨u,hu,hclose⟩ := grid_round hD hx
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  have hg : (3*(mass f:ℝ)+1)*(D:ℝ)^2 ≤ (lead f (raw u):ℝ) := by exact_mod_cast hs u hu
  rw [grid_value f hD u] at hg
  have hn : (3*(mass f:ℝ)+1)/(D:ℝ) ≤ form f (rescale u) := by
    apply (div_le_iff₀ hd).2
    apply le_of_mul_le_mul_right (a:= (D:ℝ)^2) _ (sq_pos_of_pos hd)
    nlinarith only [hg]
  have ht := form_lip f hx.1 (rescale_face hD u hu).1 (by positivity) hclose
  have he := (abs_le.mp ht).1
  have a := (div_le_iff₀ hd).1 hn
  have b : -(3*(mass f:ℝ)) / D ≤ form f x-form f (rescale u) := by convert he using 1; ring
  have hb := (div_le_iff₀ hd).1 b
  apply (div_le_iff₀ hd).2; nlinarith only [a,hb]

def Strict (f : Objective 3) := ∀ x : Fin 3 → ℝ,face x → 0<form f x

theorem compact_face : IsCompact {x : Fin 3 → ℝ | face x} := by
  have hi : IsClosed (⋃ i : Fin 3, {x : Fin 3 → ℝ | x i=1}) :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  convert (isCompact_Icc (α:=Fin 3 → ℝ) (a:=0) (b:=1)).inter_right hi using 1
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iUnion,face,cube,
    Pi.le_def,Pi.zero_apply,Pi.one_apply]
  aesop

theorem grid_exists (f : Objective 3) (hf : Strict f) : ∃ D,gridCheck f D=true := by
  have ne : {x : Fin 3 → ℝ | face x}.Nonempty := ⟨1,fun _ => ⟨zero_le_one,le_rfl⟩,0,rfl⟩
  obtain ⟨x,hx,hmin⟩ := compact_face.exists_isMinOn ne (form_cont f).continuousOn
  have hpos := hf x hx
  obtain ⟨D,hD⟩ := exists_nat_gt ((3*(mass f:ℝ)+1)/form f x)
  have hM : 0 ≤ (mass f:ℝ) := by exact_mod_cast mass_nonneg f
  have hd : 0<(D:ℝ) := (div_pos (by linarith) hpos).trans hD
  have hn : 0<D := by exact_mod_cast hd
  refine ⟨D,decide_eq_true ⟨hn,fun u hu => ?_⟩⟩
  have hg := hmin (show rescale u ∈ {x : Fin 3 → ℝ | face x} from rescale_face hn _ hu)
  have hco := (div_lt_iff₀ hpos).1 hD
  have hc : 3*(mass f:ℝ)+1 ≤ D*form f (rescale u) := by nlinarith [mul_le_mul_of_nonneg_left hg hd.le]
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg (D:ℝ))
  have hv : (3*(mass f:ℝ)+1)*(D:ℝ)^2 ≤ (lead f (raw u):ℝ) := by
    rw [grid_value f hn u]; nlinarith only [ht]
  exact_mod_cast hv

end TernaryLeading
