# Scope and correction notice — Theorem 9.4 (December 23, 2026)

This notice concerns only the companion monograph *Cubic Arithmetic Beyond Minimization*, Theorem 9.4 (one-shot shifted-tube last height). The historical PDF, TeX, Lean source, and their proof audit remain available unchanged. The companion's present theorem and formal interface must not be quoted as establishing the claimed general effective tube cutoff until repaired.

## Domain and the formal premise

The [published theorem](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/6da4c83e91a5f9122c921d05b7457f801ec39327/beyond-minimization/papers/cubic-arithmetic-beyond-minimization/Cubic-Arithmetic-Beyond-Minimization.tex#L1388-L1418) writes `X ∈ h⁻¹ℤᵐ (h ≥ 1)` but does not explicitly make h integral. Its proof homogenizes to an integer vector, which requires that restriction. The rational-h interpretation is false: take d=(1,√2), a=(0,1), β=2, B=1. For integers m≥4, set n=⌊m√2⌋+2 and choose rational h strictly between h₀=n−m√2 and min(2,h₀+m⁻³). Then 1<h<2, q=m/h, X=(m,n)/h, and
$$
\|X-qd-a\|_\infty=(h-h_0)/h<m^{-3}<q^{-2}.
$$
Yet q grows without bound with h and B bounded. This does not refute the integer-denominator variant.

The [released Lean premise](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/6da4c83e91a5f9122c921d05b7457f801ec39327/beyond-minimization/Lean/CubicArithmeticBeyondMinimization/ExternalHypotheses.lean#L106-L118), `EffectiveSubspaceHyperplane`, is stronger still: it quantifies over every real vector X, with no integer-grid condition. In the positive-margin range E=β(r_d−1)−1>δ, set h=B=C2=1, and choose X=qd+a. The residual is zero, and q^(−E)≤q^(−δ) for q≥1. The asserted alternative would imply either q≤C_exc or, for some ℓ,c₀,
$$
q c_L \le q|\ell\cdot d|=|c_0-\ell\cdot a|\le H_\ell.
$$
Taking q>max(1,C_exc,H_ell/c_L) contradicts both alternatives. The premise is therefore false in precisely the margin range used for the [last-height consequence](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/6da4c83e91a5f9122c921d05b7457f801ec39327/beyond-minimization/Lean/CubicArithmeticBeyondMinimization/Part3_SubspaceTubes.lean#L312-L332). A formally checked implication from that named premise is not a formal proof of the intended integer-grid theorem.

## What a repair needs

Require a positive integer h and integer numerators z=hX; retain q real. The corrected small-product threshold must include the tolerance loss in its denominator exponent: for E>δ>0, the pre-absorption exponent of h is (r_d+1+δ)/(E−δ), not (r_d+1)/(E−δ). A finite transverse rational row cover must be derived from the actual number-field theorem, with its height and computability bounds, rather than assumed. For a non-totally-real normal closure, use an embedding into ℂ extending the chosen real coefficient embedding; apply the correct multiplicities at the infinite places (1 for real, 2 for complex when the local absolute values are ordinary). Order the frame pivots appropriately. Fix a scale for each nonzero rational normal before invoking a uniform Liouville bound.

These are repair requirements, not a proof of the general corrected theorem. The restricted integral-grid theorem is not refuted by the two examples above. The conjugate-frame identities, exponent arithmetic, and conditional real estimate are separate valid components; their checked status does not discharge the missing number-field input. The displayed corollaries of 9.4 should likewise be regarded as pending that repair. This notice does not concern the main arbitrary-rank minimization theorem, which does not consume the companion interface.
