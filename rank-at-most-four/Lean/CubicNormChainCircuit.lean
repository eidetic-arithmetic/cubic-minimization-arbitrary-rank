import CubicNormPolyhedron
import CubicBooleanChecks

namespace CubicNormChainCircuit
open CubicNormCertificates CubicCertificateLattice CubicDenseCertificates CubicNormGates
open CubicGateFormulas CubicSignedGates CubicGateArithmetic CubicModAgreement
open scoped Matrix
set_option pp.maxSteps 600
set_option maxHeartbeats 400000

/-- A single transition carries its quadratic map, next form and the three
Euclidean divisions. All of its fields are shared wherever the next layer
uses them. -/
structure Stage (α : Type) where
  cubic : Fin 10 → α
  quad : Fin 3 → Fin 6 → α
  after : Fin 3 → α
  quot : Fin 3 → α

def emptyStage {α} (p : Pin → α) : Stage α :=
  ⟨fun _ => p .a,fun _ _ => p .a,fun _ => p .a,fun _ => p .a⟩

def wire {α} (p : Pin → α) (old : Fin 10 → α) (here : Fin 3 → α) (s : Stage α) : Pin → α
  | .old i => old i | .coeff i => s.cubic i | .quad i j => s.quad i j
  | .here i => here i | .after i => s.after i | .quotient i => s.quot i
  | j => p j

inductive Guard where
  | initial
  | step (first : Bool)
  | last (first : Bool)
  deriving DecidableEq
def Guard.formula : Guard → F Pin
  | .initial => initF
  | .step b => stepF b
  | .last b => finalF b
abbrev Job (α : Type) := Guard × (Pin → α)
def layers {α} (p : Pin → α) (first : Bool) (old : Fin 10 → α) (here : Fin 3 → α) :
    List (Stage α) → List (Job α)
  | [] => [(.last first,wire p old here (emptyStage p))]
  | s::ss => (.step first,wire p old here s)::layers p false s.cubic s.after ss

def jobs {α} (p : Pin → α) (r q : Fin 3 → α) (ss : List (Stage α)) :=
  (.initial,wire p (fun _ => p .a) r {emptyStage p with after:=r,quot:=q})::
    layers p true (fun _ => p .a) r ss

def run : List (Job ZWord) → Count Bool
  | [] => (true,0)
  | (f,v)::js => let h := f.formula.bits v; let t := run js; (h.1 && t.1,h.2+t.2+1)

private def budget (v : Guard → ℕ) : ℕ :=
  v .initial+v (.step true)+v (.step false)+v (.last true)+v (.last false)+1
private theorem budget_ok (v : Guard → ℕ) (g : Guard) : v g+1≤budget v := by
  unfold budget
  cases g with
  | initial => omega
  | step b => cases b <;> omega
  | last b => cases b <;> omega
def constantWork := budget (fun g => g.formula.work)
private theorem guard_cost (g : Guard) : g.formula.work+1≤constantWork :=
  budget_ok (fun j => j.formula.work) g

theorem jobs_length {α} (p : Pin → α) (r q : Fin 3 → α) (ss : List (Stage α)) :
    (jobs p r q ss).length=ss.length+2 := by
  have len (first : Bool) (old : Fin 10 → α) (here : Fin 3 → α) (st : List (Stage α)) :
      (layers p first old here st).length=st.length+1 := by
    induction st generalizing old here first with
    | nil => rfl
    | cons s t ih => simp [layers,ih]
  simp [jobs,len]

theorem evaluation (js : List (Job ZWord)) (w : ℕ)
    (size : ∀ j∈js,∀ i,width (j.2 i)≤w) :
    ((run js).1=true ↔ ∀ j∈js,j.1.formula.int (fun i => val (j.2 i))=true) ∧
    (run js).2≤js.length*(constantWork*(w+1)^2) := by
  induction js with
  | nil => simp [run]
  | cons j js ih =>
    obtain ⟨eq,cs⟩ := CubicGateFormulas.formula j.1.formula j.2 w (size j List.mem_cons_self)
    obtain ⟨tail,ct⟩ := ih (fun t ht => size t (List.mem_cons_of_mem _ ht))
    change (((j.1.formula.bits j.2).1 && (run js).1)=true ↔ _) ∧ _
    refine ⟨by simp only [Bool.and_eq_true,eq,tail,List.forall_mem_cons],?_⟩
    have cap := Nat.mul_le_mul_right ((w+1)^2) (guard_cost j.1)
    rw [Nat.add_mul,one_mul] at cap
    have one : 1≤(w+1)^2 := one_le_pow₀ (by omega)
    change (j.1.formula.bits j.2).2+(run js).2+1≤(js.length+1)*_
    rw [Nat.add_mul,one_mul]; omega

private def denseStep (s : Stage ℤ) : Step :=
  ⟨form cubics s.cubic,fun i => form quadratics (s.quad i)⟩
private def prior (p : env) (first : Bool) (old : Fin 10 → ℤ) :=
  if first then orderNorm (p .a) (p .b) (p .c) else form cubics old
private def output (p : env) : Map3 := fun i => form linears (fun j => p (.output i j))
private def endPass (p : env) (result : Option (Expr × Vec)) : Prop := ∃ g v,result=some (g,v) ∧
  (N p).val seed=1 ∧ 0<p .claimed ∧ p .claimed≤p .ceiling ∧
  ((N p).sub (output p)).equal (.mul (.c (p .claimed)) g)=true ∧
  applyMap (output p) v=(fun i => p (.offset i))+(mat p).mulVec (fun i => p (.lift i))

def accepted (js : List (Job ℤ)) := ∀ j∈js,j.1.formula.int j.2=true

private theorem end_equiv (p : env) (first old here) :
    accepted (layers p first old here []) ↔ endPass p (some (prior p first old,here)) := by
  simp only [accepted,layers,List.forall_mem_singleton]
  change (finalF first).int _=true ↔ _
  rw [last]; simp only [endPass,Option.some.injEq,Prod.mk.injEq,exists_eq_left',and_assoc]; simp [wire,N,prev,O,output,prior,mat]; intros; rfl

private theorem step_equiv (p : env) (first old here) (s : Stage ℤ) :
    (stepF first).int (wire p old here s)=true ↔
      ((denseStep s).form.sub (denseStep s).quad).equal (.mul (prior p first old) (prior p first old))=true ∧
      ∀ i,Rem (mat p).det (applyMap (denseStep s).quad here i) (s.after i) (s.quot i) := by
  rw [step]; rfl

private theorem walk_sound (p : env) (md : (mat p).det≠0) (ss : List (Stage ℤ)) (first old here)
    (ok : accepted (layers p first old here ss)) :
    endPass p (walk (mat p).det (prior p first old) here (ss.map denseStep)) := by
  induction ss generalizing first old here with
  | nil => exact (end_equiv ..).mp ok
  | cons s ss ih =>
    obtain ⟨next,tail⟩ : (stepF first).int (wire p old here s)=true ∧ accepted (layers p false s.cubic s.after ss) := by
      simpa only [accepted,layers,List.forall_mem_cons] using ok
    obtain ⟨ident,rem⟩ := (step_equiv ..).mp next
    have eq : reduce (mat p).det (applyMap (denseStep s).quad here)=s.after :=
      funext fun i => cert md (rem i).1 (rem i).2.1 (rem i).2.2
    simp only [List.map_cons,walk,ident,if_true,eq]
    exact ih false s.cubic s.after tail

private def autoStep (m : ℤ) (here : Vec) (s : DenseStep) : Stage ℤ :=
  let x := applyMap (fun i => form quadratics (s.quadratic i)) here
  ⟨s.cubic,s.quadratic,reduce m x,fun i => x i/m⟩
def augment (m : ℤ) (here : Vec) : List DenseStep → List (Stage ℤ)
  | [] => []
  | s::t => let z := autoStep m here s; z::augment m z.after t

private theorem walk_complete (p : env) (md : (mat p).det≠0) (ss : List DenseStep) (first old here) :
    let st := augment (mat p).det here ss
    endPass p (walk (mat p).det (prior p first old) here (st.map denseStep)) →
      accepted (layers p first old here st) := by
  induction ss generalizing first old here with
  | nil => exact (end_equiv ..).mpr
  | cons s ss ih =>
    let st := autoStep (mat p).det here s
    dsimp only [augment,List.map_cons]; intro good
    by_cases id : ((denseStep st).form.sub (denseStep st).quad).equal (.mul (prior p first old) (prior p first old))=true
    · change endPass p (walk _ _ _ (denseStep st::_)) at good
      simp only [walk,id,if_true] at good
      have rem (i) : Rem (mat p).det (applyMap (denseStep st).quad here i) (st.after i) (st.quot i) := by
        have hh := canonical (applyMap (denseStep st).quad here i) (mat p).det md
        exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
      simp only [accepted,layers,List.forall_mem_cons]
      exact ⟨(step_equiv ..).mpr ⟨id,rem⟩,ih false s.cubic st.after good⟩
    · change endPass p (walk _ _ _ (denseStep st::_)) at good
      simp only [walk,id,if_false,endPass,reduceCtorEq,false_and,exists_false] at good

private def certificate (p : env) (ss : List (Stage ℤ)) : Certificate :=
  ⟨ss.map denseStep,output p,p .claimed,fun i => p (.lift i)⟩

private theorem test_end (p : env) (ss : List (Stage ℤ)) :
    verify (N p) (mat p) (fun i => p (.offset i)) (p .ceiling) (certificate p ss)=true ↔
    endPass p (walk (mat p).det (N p) (reduce (mat p).det seed) (ss.map denseStep)) := by
  unfold verify certificate
  cases e : walk (mat p).det (N p) (reduce (mat p).det seed) (ss.map denseStep) with
  | none => simp [e,endPass]
  | some pair => rcases pair with ⟨g,v⟩; simp [e,endPass]

private theorem init_equiv (p : env) (r q : Vec) (ss : List (Stage ℤ)) :
    accepted (jobs p r q ss) ↔ (∀ i,Rem (mat p).det (seed i) (r i) (q i)) ∧
    accepted (layers p true (fun _ => p .a) r ss) := by
  simp only [accepted,jobs,List.forall_mem_cons]; change (initF.int _=true ∧ _) ↔ _
  rw [initial]; rfl

theorem sound (p : env) (md : (mat p).det≠0) (r q : Vec) (ss : List (Stage ℤ))
    (ok : accepted (jobs p r q ss)) :
    ∃ y : Vec,0<(N p).val ((fun i => p (.offset i))+(mat p).mulVec y) ∧
      (N p).val ((fun i => p (.offset i))+(mat p).mulVec y)≤p .ceiling := by
  obtain ⟨rem,pass⟩ := (init_equiv ..).mp ok
  have eq : reduce (mat p).det seed=r := funext fun i => cert md (rem i).1 (rem i).2.1 (rem i).2.2
  apply verify_sound (cert:=certificate p ss)
  apply (test_end ..).mpr; rw [eq]
  exact walk_sound p md ss true (fun _ => p .a) r pass

theorem complete (p : env) (md : (mat p).det≠0) (d : Dense) (o : d.output=fun i j => p (.output i j))
    (v : d.value=p .claimed) (l : d.residueLift=fun i => p (.lift i))
    (ok : test (p .a) (p .b) (p .c) (mat p) (fun i => p (.offset i)) (p .ceiling) d=true) :
    let m := (mat p).det
    accepted (jobs p (reduce m seed) (fun i => seed i/m) (augment m (reduce m seed) d.steps)) := by
  let m := (mat p).det
  have forget (ss : List DenseStep) (r : Vec) : (augment m r ss).map denseStep =
      ss.map (fun s => ⟨form cubics s.cubic,fun i => form quadratics (s.quadratic i)⟩) := by
    induction ss generalizing r with
    | nil => rfl
    | cons s t ih => simp only [augment,List.map_cons,ih]; rfl
  have re : certificate p (augment m (reduce m seed) d.steps)=d.certificate := by
    simp only [certificate,Dense.certificate,forget,o,v,l]; rfl
  apply (init_equiv ..).mpr
  refine ⟨fun i => ?_,?_⟩
  · have hh := canonical (seed i) m md; exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · apply walk_complete p md d.steps
    apply (test_end ..).mp
    rw [re]; exact ok

def Stage.map {α β} (f : α → β) (s : Stage α) : Stage β :=
  ⟨f ∘ s.cubic,fun i => f ∘ s.quad i,f ∘ s.after,f ∘ s.quot⟩
def mapJob {α β} (f : α → β) (j : Job α) : Job β := (j.1,f ∘ j.2)

private theorem wire_map {α β} (f : α → β) (p : Pin → α) (old here) (s : Stage α) :
    f ∘ wire p old here s=wire (f ∘ p) (f ∘ old) (f ∘ here) (s.map f) := by
  funext i; cases i <;> rfl

theorem jobs_map {α β} (f : α → β) (p : Pin → α) (r q) (ss : List (Stage α)) :
    (jobs p r q ss).map (mapJob f)=jobs (f ∘ p) (f ∘ r) (f ∘ q) (ss.map (Stage.map f)) := by
  have aux (first : Bool) (old : Fin 10 → α) (here : Fin 3 → α) (st : List (Stage α)) :
      (layers p first old here st).map (mapJob f)=layers (f ∘ p) first (f ∘ old) (f ∘ here) (st.map (Stage.map f)) := by
    induction st generalizing first old here with
    | nil => simp only [layers,List.map_cons,List.map_nil,mapJob,wire_map]; rfl
    | cons s t ih => simp only [layers,List.map_cons,mapJob,wire_map,ih]; rfl
  simp only [jobs,List.map_cons,mapJob,wire_map,aux]; rfl

def binary (p : Pin → ZWord) (r q : Fin 3 → ZWord) (ss : List (Stage ZWord)) :=
  run (jobs p r q ss)

theorem binary_spec (p : Pin → ZWord) (r q) (ss : List (Stage ZWord)) (W : ℕ)
    (widths : ∀ j∈jobs p r q ss,∀ i,width (j.2 i)≤W) :
    ((binary p r q ss).1=true ↔ accepted (jobs (val ∘ p) (val ∘ r) (val ∘ q) (ss.map (Stage.map val)))) ∧
    (binary p r q ss).2≤(ss.length+2)*(constantWork*(W+1)^2) := by
  obtain ⟨sem,work⟩ := evaluation _ W widths
  refine ⟨?_,by simpa only [binary,jobs_length] using work⟩
  rw [←jobs_map]; simp only [binary,sem,accepted,List.forall_mem_map,mapJob,Function.comp_def]

private theorem wires {α} (P : α → Prop) (p : Pin → α) (hp : ∀ i,P (p i)) (old here) (s : Stage α)
    (ho : ∀ i,P (old i)) (hh : ∀ i,P (here i))
    (hs : (∀ i,P (s.cubic i)) ∧ (∀ i j,P (s.quad i j)) ∧ (∀ i,P (s.after i)) ∧ ∀ i,P (s.quot i)) :
    ∀ i,P (wire p old here s i) := by
  intro i; cases i <;> first | apply hp | apply ho | apply hh | apply hs.1 | apply hs.2.1 | apply hs.2.2.1 | apply hs.2.2.2

def Stage.All {α} (P : α → Prop) (s : Stage α) :=
  (∀ i,P (s.cubic i)) ∧ (∀ i j,P (s.quad i j)) ∧ (∀ i,P (s.after i)) ∧ ∀ i,P (s.quot i)

theorem bounded_jobs {α} (P : α → Prop) (p : Pin → α) (r q) (ss : List (Stage α))
    (hp : ∀ i,P (p i)) (hr : ∀ i,P (r i)) (hq : ∀ i,P (q i)) (hs : ∀ s∈ss,s.All P) :
    ∀ j∈jobs p r q ss,∀ i,P (j.2 i) := by
  have aux (first : Bool) (old : Fin 10 → α) (here : Fin 3 → α) (st : List (Stage α))
      (o : ∀ i,P (old i)) (h : ∀ i,P (here i)) (ok : ∀ s∈st,s.All P) :
      ∀ j∈layers p first old here st,∀ i,P (j.2 i) := by
    induction st generalizing first old here with
    | nil =>
      simp only [layers,List.forall_mem_singleton]
      exact wires P p hp old here _ o h ⟨fun _ => hp _,fun _ _ => hp _,fun _ => hp _,fun _ => hp _⟩
    | cons s t ih =>
      have head := ok _ List.mem_cons_self
      simp only [layers,List.forall_mem_cons]
      exact ⟨wires P p hp old here s o h head,ih false s.cubic s.after head.1 head.2.2.1 (fun a h => ok a (List.mem_cons_of_mem _ h))⟩
  simp only [jobs,List.forall_mem_cons]
  exact ⟨wires P p hp _ r _ (fun _ => hp _) hr ⟨fun _ => hp _,fun _ _ => hp _,hr,hq⟩,
    aux true _ r ss (fun _ => hp _) hr hs⟩

theorem encoded (p : env) (r q) (ss : List (Stage ℤ)) (W : ℕ)
    (fits : ∀ j∈jobs p r q ss,∀ i,(j.2 i).natAbs<2^W) :
    let e := CubicSignedGates.encode W
    let out := binary (e ∘ p) (e ∘ r) (e ∘ q) (ss.map (Stage.map e))
    (out.1=true ↔ accepted (jobs p r q ss)) ∧ out.2≤(ss.length+2)*(constantWork*(W+1)^2) := by
  let js := jobs p r q ss
  let e := CubicSignedGates.encode W
  change ((run (jobs _ _ _ _)).1=true ↔ _) ∧ (run (jobs _ _ _ _)).2≤_
  rw [← jobs_map]
  have widths : ∀ k∈js.map (mapJob e),∀ i,width (k.2 i)≤W := by
    intro k hk; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact fun i => ((encode_spec W _ (fits j hj i)).2).le
  obtain ⟨sem,work⟩ := evaluation _ W widths
  refine ⟨?_,by simpa only [js,List.length_map,jobs_length] using work⟩
  rw [sem]; simp only [List.forall_mem_map,accepted,mapJob,Function.comp_apply]
  apply forall_congr'; intro j; apply forall_congr'; intro hj
  have eq : (fun i => val (e (j.2 i)))=j.2 := funext fun i => (encode_spec W _ (fits j hj i)).1
  rw [eq]

end CubicNormChainCircuit
