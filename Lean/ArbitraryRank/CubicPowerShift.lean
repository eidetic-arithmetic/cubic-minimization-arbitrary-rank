import CubicPowerProject
import CubicSignKernel

/-! Translation by a lattice point acts on algebraic coefficients.
On a quotient by ignored directions the extra real offset is harmless. -/

noncomputable section
set_option autoImplicit false
namespace CubicMin
variable {ι : Type} [Fintype ι] {x y v : Space ι} {M : Op ι}
  {d : SignDomain M} {s : PowerSystem ι} {U V : Submodule ℝ* (Space ι)}

namespace PowerRow
variable (r : PowerRow ι)

def shift (hy : AlgV (exponentiate y)) : PowerRow ι where
  I := r.I
  a i := r.a i * character (r.l i) (r.int i) (exponentiate y)
  l := r.l
  alg i := (r.alg i).mul (alg_character _ hy)
  int := r.int

theorem shift_eval (hy : AlgV (exponentiate y)) (z) :
    (r.shift hy).eval z = r.eval (z+y) := by
  unfold eval
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term,shift,character_exp,map_add,exponential_add]
  ac_rfl

end PowerRow

theorem std_sup (hu : RatSpace U) (hv : RatSpace V) (hx : x ∈ U ⊔ V) (he : StdV x) :
    ∃ a ∈ U, ∃ b ∈ V, StdV b ∧ a+b = x := by
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,h⟩ := trackV a
  obtain ⟨w,g⟩ := trackV b
  obtain ⟨n,h₁,h₂,h₃⟩ := (((hu.track h).mp ha).and (((hv.track g).mp hb).and
    (((h.add g).eq he.track).mp hab))).exists
  exact ⟨_,h₁,_,h₂,g.std n,h₃⟩

namespace PowerSystem

def shift (s : PowerSystem ι) (hy : AlgV (exponentiate y)) : PowerSystem ι where
  J := s.J
  row j := (s.row j).shift hy
  strict := s.strict

theorem shift_pass (hy : AlgV (exponentiate y)) (z) :
    (s.shift hy).Pass z ↔ s.Pass (z+y) := by
  simp only [Pass,shift,PowerRow.shift_eval]

theorem Avoids.add (h : s.Avoids U) (hy : y ∈ U) (x) : s.Pass (x+y) ↔ s.Pass x := by
  unfold Pass
  simp only [fun j => (s.row j).avoid_add (h j) hy x]

theorem Avoids.shift (h : s.Avoids U) (hy : AlgV (exponentiate y)) :
    (s.shift hy).Avoids U := h

theorem project (hs : s.Feasible d) : s.Projected d := by
  obtain ⟨x,hx,hz,hp⟩ := hs
  exact ⟨_,hx,hz,0,d.U.zero_mem,StdV.zero,by rwa [add_zero]⟩

theorem Avoids.projected (h : s.Avoids d.U) : s.Projected d ↔ s.Feasible d := by
  refine ⟨?_,project⟩
  rintro ⟨x,hx,hz,y,hy,-,hp⟩
  exact ⟨_,hx,hz,(h.add hy _).mp hp⟩

theorem lift_projected (h : LogEnvelope M) (S : RealLogIndependence) (hl : LogEntries M)
    (hc : s.Clean d) (hs : s.Strict) (hv : d.Direction v)
    (hp : (s.leading v).Projected (d.enlarge h hv)) : s.Feasible d := by
  obtain ⟨x,hx,hz,y,hy,he,hh⟩ := hp
  obtain ⟨a,ha,b,hb,ht,rfl⟩ := std_sup d.small (RatSpace.hull (M v)) hy he
  rw [add_comm a b,← add_assoc, (hc.avoid.leading v).add ha] at hh
  exact lift h S hl hc hs hv hx hz hb ht hh

#print axioms lift_projected
end PowerSystem
end CubicMin
