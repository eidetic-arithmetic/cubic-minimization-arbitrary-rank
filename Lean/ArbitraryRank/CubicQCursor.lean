import CubicQDegree

/-! A forward Euclidean algorithm with an affine accumulator. All branches have the same four registers. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin.Machine.QE
open scoped Classical
open Polynomial
open RealQE (posEnd negEnd trim approx)
variable {A B C : Zone}

structure Cursor where
  a : ℝ
  b : ℝ
  p : ℝ[X]
  q : ℝ[X]

namespace Cursor

def step (s : Cursor) : Cursor where
  a := if s.q.natDegree < s.p.natDegree then
    s.a + s.b * (posEnd (s.p * s.q) - negEnd (s.p * s.q)) else s.a
  b := if s.p.natDegree = 0 then 0 else if s.q.natDegree < s.p.natDegree then -s.b else s.b
  p := if s.q.natDegree < s.p.natDegree then s.q else s.p
  q := if s.q.natDegree < s.p.natDegree then s.p else trim s.p s.q

def run (s : Cursor) : ℕ → Cursor
  | 0 => s
  | i+1 => (run s i).step

def result (s : Cursor) (n : ℕ) : ℝ := s.a + s.b * approx n s.p s.q

theorem next (s : Cursor) (n : ℕ) : result s.step n = result s (n+1) := by
  by_cases h : s.p.natDegree = 0
  · simp [result,step,approx,h]
  by_cases e : s.q.natDegree < s.p.natDegree
  · simp only [result,step,approx,h,e,ite_true,ite_false]
    ring
  simp [result,step,approx,h,e]

theorem finish (s : Cursor) (n : ℕ) : (s.run n).a = result s n := by
  have he (k i : ℕ) : result (s.run i) k = result s (k+i) := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => rw [run,next,ih];congr 1;omega
  simpa [result,approx] using he 0 n

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000
abbrev Registers := Code × Code × List Code × List Code
def correct (v : Input) (s : Cursor) (r : Registers) :=
  rep v s.a r.1 ∧ rep v s.b r.2.1 ∧ models v s.p r.2.2.1 ∧ models v s.q r.2.2.2
def Ready (A : Zone) (s : A → Cursor) := Build A fun p => correct (A.env p) (s p)
variable {s : A → Cursor}

theorem ready : Ready A s ↔
    Expr A (fun p => (s p).a) ∧ Expr A (fun p => (s p).b) ∧
    Series A (fun p => (s p).p) ∧ Series A (fun p => (s p).q) := by
  constructor
  · rintro ⟨_,h,e⟩
    exact ⟨⟨_,h.fst,fun p => (e p).1⟩,⟨_,h.snd.fst,fun p => (e p).2.1⟩,
      ⟨_,h.snd.snd.fst,fun p => (e p).2.2.1⟩,⟨_,h.snd.snd.snd,fun p => (e p).2.2.2⟩⟩
  rintro ⟨⟨_,h,e⟩,⟨_,g,d⟩,⟨_,k,t⟩,⟨_,u,v⟩⟩
  exact ⟨_,h.pair (g.pair (k.pair u)),fun p => ⟨e p,d p,t p,v p⟩⟩

theorem Ready.step (h : Ready A s) : Ready A (fun p => (s p).step) := by
  obtain ⟨ha,hb,hp,hq⟩ := ready.mp h
  have l := hq.lower hp
  have m := hp.mul hq
  exact ready.mpr ⟨l.branch (ha.add (hb.mul (m.front.sub m.back))) ha,
    (hp.exactly (Reads.const 0)).branch Expr.zero (l.branch hb.neg hb),
    Series.branch l hq hp,Series.branch l hp (hp.trim hq)⟩

theorem Ready.run {n : A → ℕ} (h : Ready A s) (hn : Seen A n) :
    Ready A (fun p => (s p).run (n p)) := by
  refine Build.iterate (P := fun p i => correct (A.env p) ((s p).run i)) hn h ?_
  intro B j i v _ hv _ e
  have hh : Ready B (fun p => (s (j p)).run (i p)) :=
    ⟨_,hv,fun p => by dsimp only;rw [← j.env];exact e p⟩
  obtain ⟨_,ht,et⟩ := hh.step
  exact ⟨_,ht,fun p => by dsimp only;rw [j.env];exact et p⟩
end Cursor

#print axioms Cursor.finish
#print axioms Cursor.Ready.run
end CubicMin.Machine.QE
