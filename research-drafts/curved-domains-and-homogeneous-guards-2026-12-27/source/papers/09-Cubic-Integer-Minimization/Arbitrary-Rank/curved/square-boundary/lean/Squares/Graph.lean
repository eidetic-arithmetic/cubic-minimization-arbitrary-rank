import Squares.Sheet

/-!
Two tails give every integer graph. A finite family of graphs covers the
first heights of every residue class. Vertical half-lines are also charts.
-/
noncomputable section
namespace Squares.One.Sheet
open Polynomial Filter Set
variable {I : Type} [Fintype I] (F : Sheet I)

def chart (p q : ℤ[X]) : Region := (fun n => (eval n p,eval n q)) '' Ici 0
def graph (s : ℤ[X]) : Region := {b | b.2 = eval b.1 s}
def epi (s : ℤ[X]) : Region := {b | eval b.1 s ≤ b.2}
def column (s : ℤ[X]) (a : ℤ) : Region := {b ∈ epi s | b.1 = a}
def band (s : ℤ[X]) (P : ℤ) : Region := ⋃ k ∈ Ico 0 P, graph (s + C k)

theorem regular_chart (p q : ℤ[X])
    (hi : Function.Injective (fun n => (eval n p,eval n q))) :
    F.Regular (chart p q) := by
  obtain ⟨Q,hQ⟩ := F.slice p q
  have lift : ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ n ≥ 0,
      let g := C a + C d * X
      (eval n (p.comp g),eval n (q.comp g)) ∈ chart p q := by
    intro a d ha hd n hn
    exact ⟨a+d*n,add_nonneg ha (mul_nonneg hd hn),by simp [eval_comp]⟩
  have noFall (he : ¬ F.Escapes (chart p q)) : ¬ Q.Escapes := by
    rintro ⟨a,d,ha,hd,v,hv⟩
    apply he
    refine ⟨_,_,v,lift a d ha hd,fun m => ?_⟩
    filter_upwards [hv m] with n hn
    simpa [eval_comp,hQ] using hn
  constructor
  · intro he
    obtain ⟨a,_,u,hu⟩ := Problem.attained (noFall he)
    refine ⟨Q.val a u,?_⟩
    rintro _ ⟨n,hn,rfl⟩ v
    rw [← hQ]
    exact hu n hn v
  intro he hf m
  have noFlat : ¬ Q.Flat := by
    rintro ⟨a,d,ha,hd,v,c,hi',hv⟩
    apply hf
    refine ⟨_,_,v,c,?_,fun n hn => ⟨lift a d ha hd n hn,?_⟩⟩
    · intro x y h
      apply hi'
      apply Prod.ext
      · apply hi
        simpa [path,eval_comp] using congrArg Prod.fst h
      simpa [path] using congrArg Prod.snd h
    simpa [eval_comp,hQ] using hv n hn
  have fin := (Problem.coercive_iff Q).mpr ⟨noFall he,noFlat⟩ m
  apply (fin.image (fun z => ((eval z.1 p,eval z.1 q),z.2))).subset
  rintro ⟨_,v⟩ ⟨⟨n,hn,rfl⟩,hv⟩
  exact ⟨(n,v),⟨hn,by rw [hQ]; exact hv⟩,rfl⟩

variable {F} {R S : Region}

theorem Regular.union (h : F.Regular R) (k : F.Regular S) : F.Regular (R ∪ S) := by
  constructor
  · intro he
    obtain ⟨m,hm⟩ := h.lower (fun e => he (e.mono subset_union_left))
    obtain ⟨n,hn⟩ := k.lower (fun e => he (e.mono subset_union_right))
    refine ⟨min m n,fun b hb v => ?_⟩
    rcases hb with hb|hb
    · exact (min_le_left _ _).trans (hm b hb v)
    exact (min_le_right _ _).trans (hn b hb v)
  intro he hf m
  have hr := h.finite (fun e => he (e.mono subset_union_left))
    (fun e => hf (e.mono subset_union_left)) m
  have hs := k.finite (fun e => he (e.mono subset_union_right))
    (fun e => hf (e.mono subset_union_right)) m
  exact (hr.union hs).subset (fun _ hv => hv.1.imp (fun hb => ⟨hb,hv.2⟩)
    (fun hb => ⟨hb,hv.2⟩))

theorem Regular.biUnion {A : Type} {s : Set A} (hs : s.Finite)
    (U : A → Region) (h : ∀ a ∈ s, F.Regular (U a)) : F.Regular (⋃ a ∈ s, U a) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨fun _ => ⟨0,fun _ hb => False.elim hb⟩,
      fun _ _ m => by simp [low]⟩
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact (h a (mem_insert _ _)).union (ih (fun b hb => h b (mem_insert_of_mem _ hb)))

variable (F)

theorem regular_graph (s : ℤ[X]) : F.Regular (graph s) := by
  have eq : graph s = chart X s ∪ chart (-X) (s.comp (-X)) := by
    ext ⟨x,t⟩
    constructor
    · intro h
      change t = eval x s at h
      subst t
      rcases le_total 0 x with hx|hx
      · exact Or.inl ⟨x,hx,by simp⟩
      exact Or.inr ⟨-x,neg_nonneg.mpr hx,by simp [eval_comp]⟩
    · rintro (⟨n,_,h⟩|⟨n,_,h⟩) <;> rw [← h] <;> simp [graph,eval_comp]
  rw [eq]
  exact (F.regular_chart _ _ (by intro x y h; simpa using congrArg Prod.fst h)).union
    (F.regular_chart _ _ (by intro x y h; simpa using congrArg Prod.fst h))

theorem regular_column (s : ℤ[X]) (a : ℤ) : F.Regular (column s a) := by
  have eq : column s a = chart (C a) (C (eval a s) + X) := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨h,hx⟩
      change x = a at hx
      subst x
      change eval a s ≤ t at h
      exact ⟨t - eval a s,show 0 ≤ t - eval a s from sub_nonneg.mpr h,by simp⟩
    rintro ⟨n,hn,h⟩
    rw [← h]
    simp [column,epi,show 0 ≤ n from hn]
  rw [eq]
  exact F.regular_chart _ _ (by intro x y h; simpa using congrArg Prod.snd h)

theorem regular_band (s : ℤ[X]) (P : ℤ) : F.Regular (band s P) :=
  Regular.biUnion (finite_Ico _ _) _ (fun _ _ => F.regular_graph _)

theorem graph_nonempty (s : ℤ[X]) : (graph s).Nonempty := ⟨(0,eval 0 s),rfl⟩
theorem epi_nonempty (s : ℤ[X]) : (epi s).Nonempty := ⟨(0,eval 0 s),by simp [epi]⟩

end Squares.One.Sheet
