import CubicArithmeticBeyondMinimization.ExternalHypotheses
import CubicArithmeticBeyondMinimization.Part1_JetsAndFields
import CubicArithmeticBeyondMinimization.Part1_ComputeBoundary
import CubicArithmeticBeyondMinimization.Part1_NonnegAndNoSquaring
import CubicArithmeticBeyondMinimization.Part1_QuarticCubic
import CubicArithmeticBeyondMinimization.Part1_QuarticMathlib
import CubicArithmeticBeyondMinimization.Part1_QuarticMathlib2
import CubicArithmeticBeyondMinimization.Part1_FullPhaseTower
import CubicArithmeticBeyondMinimization.Part1_Bridges
import CubicArithmeticBeyondMinimization.Part2_Core.CubicInput
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightInstance
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightTwoBases
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHeightWeak
import CubicArithmeticBeyondMinimization.Part2_Core.CubicHardReduction
import CubicArithmeticBeyondMinimization.Part2_Core.CubicDimension
import CubicArithmeticBeyondMinimization.Part2_Core.CubicEquality
import CubicArithmeticBeyondMinimization.Part2_GapAndDrift
import CubicArithmeticBeyondMinimization.Part2_ComplexityAndBridges
import CubicArithmeticBeyondMinimization.Part2_Bridges
import CubicArithmeticBeyondMinimization.Part3_TernaryBoundary
import CubicArithmeticBeyondMinimization.Part3_Fiber166
import CubicArithmeticBeyondMinimization.Part3_DiophantineObstructions
import CubicArithmeticBeyondMinimization.Part3_BuchiAndSelector
import CubicArithmeticBeyondMinimization.Part3_UniformPoles
import CubicArithmeticBeyondMinimization.Part3_SubspaceTubes
import CubicArithmeticBeyondMinimization.Part3_UndecidableCutsAndBarriers
import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Geometry
import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Block
import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Scale
import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Visit
import CubicArithmeticBeyondMinimization.Part3_AdjacentMinima.Chain
import CubicArithmeticBeyondMinimization.Part3_Bridges

/-!
# Cubic Arithmetic Beyond Minimization: Master Theorem Index

This file imports every Lean 4.36.0 + Mathlib v4.36.0 module of Parts I, II, and III
and exports exact 1-to-1 aliases matching every numbered lemma and theorem in Sections 1–9
of `Cubic-Arithmetic-Beyond-Minimization.tex`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CubicBeyondMinimization.Paper

/-! ## Part I: Why Degree Three Comes First (Sections 1–3) -/

-- Section 1: Norm Jets, Field Synthesis, Face Sections, Triple-Product Norm Rank, Observations
abbrev theorem_1_1 := @Part1.JetsAndFields.norm_third_jet_recovers_multiplication
abbrev theorem_1_1_j2 := @Part1.JetsAndFields.secondJet_eq_trace
abbrev theorem_1_1_j3 := @Part1.JetsAndFields.thirdJet_eq_trace
abbrev theorem_1_2_ge3 := @Part1.JetsAndFields.norm_second_jet_not_sharp_ge3
abbrev theorem_1_2_dim2 := @Part1.JetsAndFields.norm_first_jet_not_sharp_dim2
abbrev theorem_1_3_field := @Part1.JetsAndFields.stationary_ray_field_synthesis
abbrev theorem_1_3_dim := @Part1.JetsAndFields.quadratic_dimension_saturation
abbrev theorem_1_4_hull := @Part1.JetsAndFields.affineHull_face_contacts
abbrev theorem_1_4_section := @Part1.JetsAndFields.real_nonneg_cubic_face_section
abbrev theorem_1_4_parabola := @Part1.JetsAndFields.real_nonneg_cubic_parabola_bound
abbrev theorem_1_4_card := @Part1.JetsAndFields.real_nonneg_cubic_parabola_card_le
abbrev theorem_1_5_no1 := @Part1.JetsAndFields.triple_product_no_single_norm_block
abbrev theorem_1_5_cyclic := @Part1.JetsAndFields.triple_product_cyclic_two_blocks
abbrev theorem_1_5_delian := @Part1.JetsAndFields.triple_product_three_blocks_delian
abbrev theorem_1_5_general := @Part1.JetsAndFields.triple_product_three_blocks_general
abbrev theorem_1_5_uniq := @Part1.JetsAndFields.nonGalois_algEquiv_unique
abbrev theorem_1_5_nonGalois := @Part1.JetsAndFields.triple_product_nonGalois_obstruction
abbrev theorem_1_5_trace_nondeg := @Part1.Bridges.pure_cubic_trace_form_nondegenerate
abbrev theorem_1_5_real_aut := @Part1.Bridges.nonGalois_real_pure_cubic_aut_trivial
abbrev theorem_1_5_pure_3block := @Part1.Bridges.general_pure_cubic_three_norm_blocks
abbrev theorem_1_5_norm_exp := @Part1.Bridges.cubic_field_norm_expansion
abbrev theorem_1_5_exists_3block := @Part1.Bridges.cubic_field_exists_three_block_identity
abbrev theorem_1_5_cyclic_gen := @Part1.Bridges.cubic_field_cyclic_two_block_general
abbrev theorem_1_5_nonGalois_gen := @Part1.Bridges.cubic_field_nonGalois_two_block_impossible
abbrev theorem_1_6_fwd := @Part1.JetsAndFields.lawCubic_normalized_separately_additive
abbrev theorem_1_6_bijection := @Part1.JetsAndFields.positive_cubic_observation_bijection
abbrev theorem_1_6_sharp := @Part1.JetsAndFields.positive_cubic_degree_three_sharp

-- Section 2: The Compute / Not-Compute Boundary & Sublevel vs. Equality Chasm (Theorems 2.1–2.4)
abbrev theorem_2_1_norm_id := @Part1.ComputeBoundary.delian_norm_identity
abbrev theorem_2_1_unit := @Part1.ComputeBoundary.delian_unit_preserves_norm
abbrev theorem_2_1_pell_gate := @Part1.ComputeBoundary.delian_pell_gate_exact
abbrev theorem_2_1_power_deg := @Part1.ComputeBoundary.power_graph_leading_form_barrier
abbrev theorem_2_1_a43_double_root := @Part1.NonnegAndNoSquaring.cubic_double_root_vanishes
abbrev theorem_2_1_a43_line_flat := @Part1.NonnegAndNoSquaring.nonneg_cubic_zero_line_vanishing
abbrev theorem_2_1_a43_rat_trace := @Part1.NonnegAndNoSquaring.rational_trace_descent
abbrev theorem_2_1_a43_ilp := @Part1.NonnegAndNoSquaring.strict_int_ineq_iff
abbrev theorem_2_1_a43_no_trilinear := @Part1.NonnegAndNoSquaring.diagonal_buchi_cubic_no_trilinear
abbrev theorem_2_1_a63_aniso := @Part1.NonnegAndNoSquaring.delian_anisotropic
abbrev theorem_2_1_a63_four_zeros := @Part1.NonnegAndNoSquaring.cubic_four_zeros_forces_top_zero
abbrev theorem_2_1_a63_no_4AP := @Part1.NonnegAndNoSquaring.delian_no_4AP
abbrev theorem_2_1_a63_top_nonneg := @Part1.NonnegAndNoSquaring.lattice_nonneg_top_form_nonneg
abbrev theorem_2_1_a63_tube := @Part1.NonnegAndNoSquaring.parabolic_tube_from_nondeg_hessian
abbrev theorem_2_1_a63_halfspace := @Part1.NonnegAndNoSquaring.complex_norm_cone_halfspace
abbrev theorem_2_1_convex := @Part1.Bridges.nonneg_cubic_zero_set_convex
abbrev theorem_2_1_aff_hull := @Part1.Bridges.nonneg_cubic_affine_hull_vanishing
abbrev theorem_2_1_pos_ray := @Part1.Bridges.complex_norm_positive_ray_cutoff
abbrev theorem_2_1_neg_empty := @Part1.Bridges.complex_norm_negative_ray_empty_cone_cutoff
abbrev theorem_2_1_neg_tangent := @Part1.Bridges.complex_norm_negative_ray_tangent_cutoff
abbrev theorem_2_1_concave_proj := @Part1.Bridges.concave_polyhedral_witness_projection
abbrev theorem_2_2_chord := @Part1.ComputeBoundary.six_point_cubic_chord_identity
abbrev theorem_2_2_sharp := @Part1.ComputeBoundary.six_point_quartic_sharpness
abbrev theorem_2_2_param := @Part1.ComputeBoundary.param_four_point_cubic_chord_identity
abbrev theorem_2_2_extrap := @Part1.ComputeBoundary.dyadic_slack_extrapolation
abbrev theorem_2_2_contra := @Part1.ComputeBoundary.signed_cubic_square_chord_contradiction
abbrev theorem_2_2_count := @Part1.ComputeBoundary.signed_cubic_square_count_le
abbrev theorem_2_2_five_pt := @Part1.NonnegAndNoSquaring.five_point_cubic_chord_identity
abbrev theorem_2_2_five_pt_contra := @Part1.NonnegAndNoSquaring.five_point_cubic_sign_contradiction
abbrev theorem_2_2_band_dev := @Part1.NonnegAndNoSquaring.polynomial_band_midpoint_deviation
abbrev theorem_2_2_unrestricted_count := @Part1.NonnegAndNoSquaring.unrestricted_count_of_descent
abbrev theorem_2_2_no_tail := @Part1.NonnegAndNoSquaring.unrestricted_no_full_tail
abbrev theorem_2_2_no_prog := @Part1.NonnegAndNoSquaring.unrestricted_no_full_progression
abbrev theorem_2_2_diag := @Part1.Bridges.escaping_witness_diagonalization
abbrev theorem_2_2_galois_join := @Part1.Bridges.galois_join_projector_invariance
abbrev theorem_2_2_splice := @Part1.Bridges.escaping_splicing_contradiction
abbrev theorem_2_3_master := @QuarticGraphDefinability.unimod_nonneg_zero_iff
abbrev theorem_2_3_sq := @QuarticGraphDefinability.unimod_nonneg_defines_sq
abbrev theorem_2_3_bounded := @QuarticGraphDefinability.bounded_below_zero_iff
abbrev theorem_2_3_bounded_sq := @QuarticGraphDefinability.bounded_below_defines_sq
abbrev theorem_2_3_comp_sq := @QuarticGraphDefinability.quartic_completing_square
abbrev theorem_2_3_pos_quartic := @QuarticGraphDefinability.universal_quartic_pos_defines
abbrev theorem_2_3_neg_quartic := @QuarticGraphDefinability.universal_quartic_neg_defines
abbrev theorem_2_3_sharpness := @QuarticGraphDefinability.unimod_sharpness_counterexample
abbrev theorem_2_3_compress := @QuarticGraphDefinabilityExtensions.quartic_to_cubic_1witness_compression
abbrev theorem_2_4_bezout_ceiling := @QuarticGraphDefinability.three_quad_bezout_obstruction
abbrev theorem_2_4_padic := @QuarticGraphDefinabilityMathlib.f115_gamma2_padicInt_obstruction
abbrev theorem_2_4_no_line := @QuarticGraphDefinabilityExtensions.f115_no_rational_line_all
abbrev theorem_2_4_perm_deg := @QuarticGraphDefinabilityExtensions.ellipsoid_det_perm_degree_eq
abbrev theorem_2_4_det_deg := @QuarticGraphDefinabilityExtensions.ellipsoid_det_totalDegree_le
abbrev theorem_2_4_ellipsoid := @QuarticGraphDefinabilityExtensions.real_empty_ellipsoid_degree_bound
abbrev theorem_2_4_pell := @QuarticGraphDefinabilityMathlib.pell_hyperbola_infinite_solutions
abbrev theorem_2_4_aniso := @QuarticGraphDefinabilityMathlib.h10_3_never_anisotropic
abbrev theorem_2_4_schur_empty := @Part1.Bridges.schur_complement_real_empty_ellipsoid
abbrev theorem_2_4_ceiling := @Part1.Bridges.real_empty_ellipsoid_power_graph_ceiling

-- Section 3: Full-Phase Cubic Operators & Three-Stage Period Tower (Theorems 3.1 & 3.2)
abbrev theorem_3_1_cocycle := @FullPhaseCubic.cocycle
abbrev theorem_3_1_per_iff := @FullPhaseCubic.per_iff
abbrev theorem_3_1_B_x := @FullPhaseCubic.B_additive_in_x
abbrev theorem_3_1_B_k := @FullPhaseCubic.B_additive_in_k
abbrev theorem_3_1_c := @FullPhaseCubic.c_additive
abbrev theorem_3_1_nerode := @FullPhaseCubic.nerode
abbrev theorem_3_1_sep1 := @FullPhaseCubic.sep_stage1
abbrev theorem_3_1_sep2 := @FullPhaseCubic.sep_stage2
abbrev theorem_3_1_sep3 := @FullPhaseCubic.sep_stage3
abbrev theorem_3_1_tower_product := @FullPhaseCubic.nphase_eq_unconditional
abbrev theorem_3_2_killing := @FullPhaseCubic.character_killing
abbrev theorem_3_2_k1_killing := @FullPhaseCubic.k1_character_killing
abbrev theorem_3_2_shift := @FullPhaseCubic.x3x_shift
abbrev theorem_3_2_s4_zero := @FullPhaseCubic.x3x_sum_zero
abbrev theorem_3_2_x3_sum := @FullPhaseCubic.x3_sum

/-! ## Part II: Complexity, Succinctness, and Exponential-Tower Optimizer Heights (Sections 4–6) -/

-- Section 4: Lemma 4.1 (Two-Logarithm Separation) & Theorem 4.1 (E_{m+1} Optimizer Height Towers)
abbrev lemma_4_1_two_bases := @CubicMin.Height.two_bases
abbrev lemma_4_1_weak := @CubicMin.Height.weak
abbrev theorem_4_1_tower := @CubicMin.Height.optimizer_lower
abbrev theorem_4_1_attained := @CubicMin.Input.attained

-- Section 5: Theorem 5.1 (NEXP-Hardness), Theorem 5.2 (Single Norm & OptEXP), Theorem 5.3 (Ternary Circuit)
abbrev theorem_5_1_reduction := @CubicMin.Hard.Program.reduction
abbrev theorem_5_1_poly_red := @Part2.Bridges.nexp_bounded_arithmetic_poly_reduction
abbrev theorem_5_2_plastic_exp := @Part2.ComplexityAndBridges.plastic_norm_one_plus_T
abbrev theorem_5_2_trace_sq := @Part2.ComplexityAndBridges.trace_square_test_iff
abbrev theorem_5_2_priced_min := @Part2.ComplexityAndBridges.priced_objective_exact_min
abbrev theorem_5_2_optexp_max := @Part2.ComplexityAndBridges.optexp_truthful_transcript_max
abbrev theorem_5_2_optexp_parity := @Part2.Bridges.optexp_negated_min_and_parity
abbrev theorem_5_3_disc_bracket := @Part2.ComplexityAndBridges.unitregister_disc_and_root_bracket
abbrev theorem_5_3_power_pos := @Part2.ComplexityAndBridges.unitregister_power_positivity
abbrev theorem_5_3_double_root := @Part2.ComplexityAndBridges.unitnand_double_root_transfer
abbrev theorem_5_3_gather := @Part2.ComplexityAndBridges.unitnand_cubic_gather_distinct
abbrev theorem_5_3_vandermonde := @Part2.ComplexityAndBridges.unitnand_trinomial_vandermonde
abbrev theorem_5_3_circuit_equiv := @Part2.Bridges.nand_circuit_parsimonious_bijection
abbrev theorem_5_3_circuit_sat := @Part2.Bridges.nand_circuit_sat_iff_compiled
abbrev theorem_5_3_fund_unit := @Part2.Bridges.unitregister_fundamental_unit_bound
noncomputable abbrev theorem_5_3_coset_equiv := @Part2.Bridges.unitregister_coset_bijection
abbrev theorem_5_3_low_pow := @Part2.Bridges.unitregister_low_powers_excluded
abbrev theorem_5_3_nand_table := @Part2.Bridges.unitnand_full_gate_truth_table

-- Section 6: Theorem 6.1 (Conjugate Spaces & Gap-3), Theorem 6.2 (Cubic Drift), Theorem 6.3 (Elliptic Minima)
abbrev theorem_6_1_dim := @CubicSupports.Configuration.dimension
abbrev theorem_6_1_conjugate_budget := @CubicSupports.Configuration.three
abbrev theorem_6_1_cayley_nodes := @Part2.GapAndDrift.cayley_four_nodal_singular_locus
abbrev theorem_6_1_cayley_le4 := @Part2.GapAndDrift.cayley_singular_lines_card_le_four
abbrev theorem_6_1_no_gap_1_3 := @Part2.GapAndDrift.gap_one_and_gap_three_impossible
abbrev theorem_6_1_node_line := @Part2.Bridges.SymTrilinear.cubic_line_through_two_singular_points
abbrev theorem_6_1_three_nodes := @Part2.Bridges.SymTrilinear.cubic_plane_through_three_nodes_splits
abbrev theorem_6_1_four_coplanar := @Part2.Bridges.SymTrilinear.cubic_four_coplanar_nodes_vanishes
abbrev theorem_6_1_odd_orbit := @Part2.Bridges.involution_unique_fixed_point_odd_card
abbrev theorem_6_1_uniq_real := @Part2.Bridges.unique_real_singular_line
abbrev theorem_6_1_cayley_form := @Part2.Bridges.four_independent_nodes_cayley_form
abbrev theorem_6_1_gap3_contra := @Part2.Bridges.gap_three_cayley_orbit_contradiction
abbrev theorem_6_2_sphere := @Part2.GapAndDrift.cubic_drift_sphere_norm_identity
abbrev theorem_6_2_penalty := @Part2.GapAndDrift.cubic_drift_sphere_step_penalty
abbrev theorem_6_2_nonneg := @Part2.GapAndDrift.cubic_drift_nonneg_of_Q_nonneg
abbrev theorem_6_2_drift_iff := @Part2.GapAndDrift.cubic_drift_unbounded_iff_strict_quadratic
abbrev theorem_6_2_ilp := @Part2.GapAndDrift.cubic_drift_ilp_dichotomy
abbrev theorem_6_2_orthant := @Part2.GapAndDrift.cubic_drift_full_orthant_lower_bound
abbrev theorem_6_2_succinct_ilp := @Part2.Bridges.succinct_ilp_to_cubic_drift_unbounded
abbrev theorem_6_3_collinearity := @Part2.ComplexityAndBridges.elliptic_collinearity_row_dependence
abbrev theorem_6_3_polar := @Part2.ComplexityAndBridges.elliptic_polar_completion_identity
abbrev theorem_6_3_cone_tube := @Part2.ComplexityAndBridges.elliptic_cone_absorption_tube
abbrev theorem_6_3_quintic_uniq := @Part2.Bridges.quintic_signature_one_two_unique_real_root
abbrev theorem_6_3_quintic_irred := @Part2.Bridges.quintic_eisenstein_irreducible
abbrev theorem_6_3_weierstrass_pos := @Part2.Bridges.quintic_positive_weierstrass_root
abbrev theorem_6_3_set_eq := @Part2.Bridges.elliptic_rank_five_minimum_set_eq
abbrev theorem_6_3_box_2adic := @Part2.Bridges.rational_box_dyadic_2adic_witness
abbrev theorem_6_3_elim_irred := @Part2.Bridges.weierstrass_elim_quintic_irred_rat

/-! ## Part III: Exact Boundary of Ternary Signed Cubics, Obstructions & Undecidability (Sections 7–9) -/

-- Section 7: Theorem 7.1 (Non-ADE & Non-Normal Decision) & Theorem 7.2 (Sha[3] Embedding)
abbrev theorem_7_1_infty := @Part3.TernaryBoundary.double_line_infty_periodic_mod_R
abbrev theorem_7_1_affine_scale := @Part3.TernaryBoundary.affine_double_line_scaling
abbrev theorem_7_1_affine_g_ne0 := @Part3.TernaryBoundary.affine_double_line_g_ne_zero
abbrev theorem_7_1_affine_lock := @Part3.TernaryBoundary.affine_double_line_congruence_lock
abbrev theorem_7_1_norm_form := @Part3.TernaryBoundary.norm_form_cubic_iff_linear
abbrev theorem_7_1_cuspidal := @Part3.TernaryBoundary.singular_cone_cuspidal_param
abbrev theorem_7_1_universal := @Part3.TernaryBoundary.singular_cone_universal_param
abbrev theorem_7_1_a46_bezout := @Part3.UndecidableCutsAndBarriers.a46_caseA_bezout_divisor_bound
abbrev theorem_7_1_a46_transfer := @Part3.UndecidableCutsAndBarriers.a46_caseA_mod_R_transfer
abbrev theorem_7_1_a46_g2 := @Part3.UndecidableCutsAndBarriers.a46_caseB_g2_scaling
abbrev theorem_7_1_a46_deg4 := @Part3.UndecidableCutsAndBarriers.a46_caseB_degree4_bezout_bound
abbrev theorem_7_1_sing_hyp := @Part3.Bridges.cubic_singular_hyperplane_vanishing
abbrev theorem_7_1_caseA_dec := @Part3.Bridges.non_normal_caseA_periodic_iff
abbrev theorem_7_2_cone_sha := @Part3.TernaryBoundary.homogeneous_cubic_iff_single_affine
abbrev theorem_7_2_real_local := @Part3.TernaryBoundary.cone_sha_preserves_real_solubility
abbrev theorem_7_2_mod_p := @Part3.TernaryBoundary.cone_sha_preserves_mod_p_pow
abbrev theorem_7_2_mod_coprime := @Part3.TernaryBoundary.cone_sha_preserves_mod_coprime
abbrev theorem_7_2_selmer := @Part3.TernaryBoundary.selmer_iff_single_affine_cubic
abbrev theorem_7_2_vertex_unit := @Part3.UndecidableCutsAndBarriers.a40_vertex_zero_at_unit_prime
abbrev theorem_7_2_local_at_p := @Part3.UndecidableCutsAndBarriers.a40_local_at_p_exact
abbrev theorem_7_2_cex_adm := @Part3.UndecidableCutsAndBarriers.a40_cex_admissible
abbrev theorem_7_2_cex_z2 := @Part3.UndecidableCutsAndBarriers.a40_cex_vertex_vs_global
abbrev theorem_7_2_cone_dec := @Part3.Bridges.smooth_cone_decidable_of_rational_decidable

-- Section 8: Theorems 8.1–8.4 (Cubic Wall, Fiber 166, Real Impotence & Reciprocity, Vieta)
abbrev theorem_8_1_identities := @Part3.DiophantineObstructions.cubic_wall_eisenstein_identities
abbrev theorem_8_1_primes := @Part3.DiophantineObstructions.cubic_wall_prime_divisors_mod3
abbrev theorem_8_1_local := @Part3.DiophantineObstructions.cubic_wall_everywhere_locally_soluble
abbrev theorem_8_1_global := @Part3.DiophantineObstructions.cubic_wall_no_integer_solution
abbrev theorem_8_2_polar := @Part3.Fiber166.ternary_polar_even_val
abbrev theorem_8_2_fiber166 := @Part3.Fiber166.fiber166_no_rational_point
abbrev theorem_8_3_odd_root := @Part3.DiophantineObstructions.cubic_odd_degree_has_real_root
abbrev theorem_8_3_indef := @Part3.DiophantineObstructions.indefinite_quadratic_has_real_root
abbrev theorem_8_3_flip := @Part3.DiophantineObstructions.two_eigenvalue_indefinite_flip
abbrev theorem_8_3_s2_mod9 := @Part3.DiophantineObstructions.s2_mod9_excludes_3_div_x
abbrev theorem_8_3_s2_parity := @Part3.DiophantineObstructions.s2_primary_associate_parity
abbrev theorem_8_3_s2_nocube := @Part3.DiophantineObstructions.s2_two_not_cube_mod_norm
abbrev theorem_8_3_counterex := @Part3.DiophantineObstructions.reciprocity_four_coord_counterexample
abbrev theorem_8_3_norm2_cube := @Part3.Bridges.norm2_zero_mod_p_forces_cube
abbrev theorem_8_3_hensel := @Part3.Bridges.hensel_lift_cube_root_two
abbrev theorem_8_3_crt := @Part3.Bridges.crt_cube_root_two
abbrev theorem_8_3_s2_global := @Part3.Bridges.s2_cubic_reciprocity_no_int_point
abbrev theorem_8_4_vieta := @Part3.DiophantineObstructions.vieta_involutions_preserve_cubic
abbrev theorem_8_4_lattice := @Part3.DiophantineObstructions.vieta_rectangular_lattice_invariance

-- Section 9: Theorems 9.1 (Adjacent Minima), 9.2 (Büchi Compression), 9.3 (Uniform Poles), 9.4 (Shifted Tubes)
abbrev theorem_9_1_slab := @Adjacent.slab
abbrev theorem_9_1_chain := @Adjacent.chain_gap
abbrev theorem_9_1_compare := @Part3.BuchiAndSelector.adjacent_selector_compare
abbrev theorem_9_1_undec := @Part3.BuchiAndSelector.adjacent_selector_undecidable
abbrev theorem_9_1_prod_obs := @Part3.BuchiAndSelector.two_product_ideal_cubic_spurious_zero
abbrev theorem_9_1_ideal_exact := @Part3.Bridges.two_product_cubic_vanishing_ideal_exact
abbrev theorem_9_1_spurious_zero := @Part3.Bridges.two_product_cubic_always_has_spurious_zero
abbrev theorem_9_2_buchi_sign := @Part3.BuchiAndSelector.buchiChain_sign_invariant
abbrev theorem_9_2_buchi_sq := @Part3.BuchiAndSelector.buchi_diagonal_squaring
abbrev theorem_9_2_buchi_mul := @Part3.BuchiAndSelector.buchi_diagonal_multiplication
abbrev theorem_9_2_buchi_lin := @Part3.BuchiAndSelector.buchi_diagonal_linear_eq
abbrev theorem_9_3_c4 := @ThreeTools.UniformPoles.c4_formula
abbrev theorem_9_3_delta := @ThreeTools.UniformPoles.Delta_formula
abbrev theorem_9_3_bezout := @ThreeTools.UniformPoles.bezout_c4Fac_Q5
abbrev theorem_9_3_gcd := @ThreeTools.UniformPoles.gcd_c4Fac_Q5_dvd
abbrev theorem_9_3_fibers := @ThreeTools.UniformPoles.smooth_reference_fibers
abbrev theorem_9_3_mod2 := @ThreeTools.UniformPoles.mod2_minimality
abbrev theorem_9_3_mod3 := @ThreeTools.UniformPoles.mod3_minimality
abbrev theorem_9_3_mod53_N := @ThreeTools.UniformPoles.mod53_N_not_dvd_sq
abbrev theorem_9_3_mod53_c4 := @ThreeTools.UniformPoles.mod53_c4Fac_of_dvd
abbrev theorem_9_3_paired := @ThreeTools.UniformPoles.paired_index_identities
abbrev theorem_9_3_Pt := @ThreeTools.UniformPoles.P_t_on_E_t
abbrev theorem_9_3_Q5_pos := @ThreeTools.UniformPoles.Q5_ge_t5_pos
abbrev theorem_9_3_Q5_neg := @ThreeTools.UniformPoles.Q5_ge_t5_neg
abbrev theorem_9_3_suffix := @ThreeTools.UniformPoles.u4_seed_uniform_exponential_suffix
abbrev theorem_9_4_sharp3 := @AffineRays.SubspaceTubes.sharpness_boundary_r3
abbrev theorem_9_4_margin4 := @AffineRays.SubspaceTubes.margin_pos_cubic_ge4
abbrev theorem_9_4_r4 := @AffineRays.SubspaceTubes.cubic_r4_exponents
abbrev theorem_9_4_dep := @AffineRays.SubspaceTubes.dependent_block_min_exponents
abbrev theorem_9_4_septic := @AffineRays.SubspaceTubes.septic_exponents_14_3_10_3
abbrev theorem_9_4_fobs := @AffineRays.SubspaceTubes.f_obs_exponents_4_3
abbrev theorem_9_4_golay := @AffineRays.SubspaceTubes.golay_11block_exponents
abbrev theorem_9_4_dom := @AffineRays.SubspaceTubes.trivial_regime_strictly_dominated
abbrev theorem_9_4_tubeFrame := @AffineRays.SubspaceTubes.tubeFrame_linearIndependent
abbrev theorem_9_4_frame := @AffineRays.SubspaceTubes.galoisFrame_linearIndependent
abbrev theorem_9_4_eval := @AffineRays.SubspaceTubes.galoisFrame_eval_on_rat
abbrev theorem_9_4_trigger := @AffineRays.SubspaceTubes.subspace_trigger_rpow
abbrev theorem_9_4_cutoff := @AffineRays.SubspaceTubes.one_shot_hyperplane_cutoff
abbrev theorem_9_4_last_height := @AffineRays.SubspaceTubes.shifted_tube_effective_last_height
abbrev theorem_9_5_adaptive_iff := @Part3.UndecidableCutsAndBarriers.cubic_menu_adaptive_iff_no_common_zero
abbrev theorem_9_5_adaptive_undec := @Part3.UndecidableCutsAndBarriers.cubic_menu_adaptive_undecidable
abbrev theorem_9_5_uniform_padic := @Part3.UndecidableCutsAndBarriers.cubic_menu_uniform_padic_obstruction
abbrev theorem_9_5_zp_odd := @Part3.Bridges.padicInt_definable_odd_prime
abbrev theorem_9_5_zp_two := @Part3.Bridges.padicInt_definable_two
abbrev theorem_9_5_compact := @Part3.Bridges.uniform_padic_recovery_iff_exact_separation
abbrev theorem_9_6_r1_sound := @Part3.UndecidableCutsAndBarriers.a55_single_square_cubic_sound
abbrev theorem_9_6_r2_false_zero := @Part3.UndecidableCutsAndBarriers.a55_buchi_two_square_cubic_always_has_false_zero
abbrev theorem_9_6_general_kkt := @Part3.UndecidableCutsAndBarriers.a55_general_two_constraint_false_zero_criterion
abbrev theorem_9_6_fermat_cross := @Part3.UndecidableCutsAndBarriers.a55_fermat_cubic_cone_two_sided_crossing

end CubicBeyondMinimization.Paper
