import CubicMinimizationAllRank

-- Stage 1: Lattice geometry, clipping, base-p scaling, and Hadamard–pigeonhole gap extraction
#print axioms CubicMinimizationAllRank.quotient_distance_lower_bound
#print axioms CubicMinimizationAllRank.turning_price_lower_bound
#print axioms CubicMinimizationAllRank.unimodular_2d_area_identity
#print axioms CubicMinimizationAllRank.clip_product_bound
#print axioms CubicMinimizationAllRank.base_scale_with_height
#print axioms CubicMinimizationAllRank.pigeonhole_gap_extraction
#print axioms CubicMinimizationAllRank.hadamard_gap_extraction

-- Stage 2: Strong-induction Noetherian descent and S-unit cutoffs
#print axioms CubicMinimizationAllRank.vojta_positive_rank_step
#print axioms CubicMinimizationAllRank.relative_gap_descent
#print axioms CubicMinimizationAllRank.effective_subspace_from_vojta
#print axioms CubicMinimizationAllRank.effective_sunit_cutoff_induction

-- Stage 3: Real logarithm independence and derivation transfer from Complex Schanuel
#print axioms CubicMinimizationAllRank.complexSchanuel_algebraicIndependent
#print axioms CubicMinimizationAllRank.realLogIndependence_from_schanuel
#print axioms CubicMinimizationAllRank.derivation_transfer_inverse
#print axioms CubicMinimizationAllRank.sign_query_recursion_terminates

-- Stage 4: Cubic recession geometry, boundary-flag invariant, and exact attainment
#print axioms CubicMinimizationAllRank.CubicForm.ray_expansion
#print axioms CubicMinimizationAllRank.CubicForm.recession_inequalities
#print axioms CubicMinimizationAllRank.CubicForm.shift_of_self_orth
#print axioms CubicMinimizationAllRank.CubicForm.flag_step_invariant
#print axioms CubicMinimizationAllRank.rational_grid_attains_min

-- Stage 5: Conjugate-triple idempotent symmetry and norm-one torus invariance
#print axioms CubicMinimizationAllRank.ConjugateTripleBlock.algebra_identities
#print axioms CubicMinimizationAllRank.norm_one_torus_invariance

-- Stage 6: Mathlib.Computability Turing-machine theorems and master composition
#print axioms CubicMinimizationAllRank.computable_alternating_search
#print axioms CubicMinimizationAllRank.computable_escape_decider
#print axioms CubicMinimizationAllRank.computable_sieve_threshold_decider
#print axioms CubicMinimizationAllRank.computable_exact_min_search
#print axioms CubicMinimizationAllRank.three_way_verdict_exists
#print axioms CubicMinimizationAllRank.all_rank_cubic_minimization_from_openai
