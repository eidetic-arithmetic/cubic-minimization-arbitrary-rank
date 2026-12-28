import Squares.Flat
import Squares.Convexity
import Squares.SectionDegree
import Squares.Escape
import Squares.Residues
import Squares.Grid
import Squares.DigitFinite
import Squares.DigitScore
import Squares.DigitUniversal
import Squares.Parity
import Squares.DigitDegree
import Squares.DigitConvex
import Squares.HeightBound
import Squares.Shears
import Squares.Eventual
import Squares.Window
import Squares.Coordinate
import Squares.Selection
import Squares.Transference
import Squares.Parameter
import Squares.Fixed
import Squares.Global
import Squares.Localization
import Squares.Column
import Squares.High
import Squares.Epi
import Squares.OneSquare
import Squares.RationalHeight
import Squares.Halfspace
import Squares.Rank
import Squares.Classification
import Squares.Embedding
import Squares.WeightedImages
import Squares.WeightedExpansion
import Squares.Hardness
import Squares.PadClassification
import Squares.Strip
import Squares.CoverData
import Squares.Differences
import Squares.ThresholdTests
import Squares.MinimumTests
import Squares.ProperTests
import Squares.Extract
import Squares.GraphTests
import Squares.CompareBand
import Squares.TailTests
import Squares.SolveEpi
import Squares.EpiTests
import Squares.RationalTests
import Squares.EasyTests
import Squares.StaticTests
import Squares.GuardTests

/-! Public axiom inventory for the boundary verification. -/
#print axioms Squares.Circuit.one_square
#print axioms Squares.guard_eq
#print axioms Squares.Circuit.controls
#print axioms Squares.bigMultiplier
#print axioms Squares.noCarry
#print axioms Squares.decode
#print axioms Squares.nonmember_cutoff
#print axioms Squares.Circuit.member_section
#print axioms Squares.nonmember_finite
#print axioms Squares.positive_definite
#print axioms Squares.nonmember_unique
#print axioms Squares.exact_image
#print axioms Squares.unbounded_iff
#print axioms Squares.coercive_iff
#print axioms Squares.fibre_finite_iff
#print axioms Squares.built_polynomial
#print axioms Squares.Built.signed
#print axioms Hilbert10.REPred.dioph_nat
#print axioms Squares.represents_re
#print axioms Squares.universal_images
#print axioms Squares.undecidable
#print axioms Squares.form_degree
#print axioms Squares.form_family
#print axioms Squares.flat_section
#print axioms Squares.polynomial_family
#print axioms Squares.flat_undecidable
#print axioms Squares.height_strict
#print axioms Squares.free_strict
#print axioms Squares.reverse_strict
#print axioms Squares.sharp_section
#print axioms Squares.degree_rigidity
#print axioms Squares.escape_degree
#print axioms Squares.Digits.edge_bound
#print axioms Squares.Digits.powers
#print axioms Squares.Digits.ratio
#print axioms Squares.Digits.first_step
#print axioms Squares.Digits.shifted
#print axioms Squares.Digits.small_slot
#print axioms Squares.Digits.eval_reading
#print axioms Squares.Digits.all_products
#print axioms Squares.Digits.true_reports
#print axioms Squares.Digits.Read.read_exact
#print axioms Squares.Digits.System.accepted
#print axioms Squares.Digits.System.controls
#print axioms Squares.Digits.System.exact_grid
#print axioms Squares.Digits.System.decode
#print axioms Squares.Digits.System.cutoff
#print axioms Squares.Digits.System.Same.free
#print axioms Squares.Digits.System.Same.point
#print axioms Squares.Digits.System.nonmember_finite
#print axioms Squares.Digits.System.unique_zero
#print axioms Squares.Digits.System.build_value
#print axioms Squares.Digits.System.at_origin
#print axioms Squares.Digits.System.score_below
#print axioms Squares.Digits.System.member_infinite
#print axioms Squares.Digits.System.exact_image
#print axioms Squares.Digits.System.fibre_finite_iff
#print axioms Squares.Digits.polynomial_solves
#print axioms Squares.Digits.universal_images
#print axioms Squares.Digits.undecidable
#print axioms Squares.Digits.System.no_congruence_section
#print axioms Squares.Digits.System.no_polynomial_section
#print axioms Squares.Digits.first_column_difference
#print axioms Squares.Digits.trace_parity
#print axioms Squares.Digits.System.form_eq
#print axioms Squares.Digits.System.form_eval₂
#print axioms Squares.Digits.System.form_degree
#print axioms Squares.Digits.System.polynomial_family
#print axioms Squares.Digits.System.height_strict
#print axioms Squares.Digits.System.reverse_strict
#print axioms Squares.Digits.System.free_strict
#print axioms Squares.Digits.System.positive_definite
#print axioms Squares.One.on_axis
#print axioms Squares.One.round_exact
#print axioms Squares.One.round_quarter
#print axioms Squares.One.Normal.normalize
#print axioms Squares.One.Normal.compare
#print axioms Squares.One.Normal.real_bound
#print axioms Squares.One.Normal.of_four
#print axioms Squares.One.Normal.lower_bound
#print axioms Squares.One.Normal.exclude
#print axioms Squares.One.downward
#print axioms Squares.One.Normal.first_shear
#print axioms Squares.One.Normal.second_shear
#print axioms Squares.One.Normal.period_law
#print axioms Squares.One.Stair.split
#print axioms Squares.One.Vertical.threshold
#print axioms Squares.One.Vertical.coercive
#print axioms Squares.One.Vertical.linear_unbounded
#print axioms Squares.One.Vertical.linear_coercive
#print axioms Squares.One.replace_span
#print axioms Squares.One.Covers.residues
#print axioms Squares.One.Size.descent
#print axioms Squares.One.Size.exists_reduced
#print axioms Squares.One.sign_at
#print axioms Squares.One.width_le
#print axioms Squares.One.PositiveFamily.size
#print axioms Squares.One.all_principal
#print axioms Squares.One.Active.nonsingular
#print axioms Squares.One.Active.scale
#print axioms Squares.One.Active.max_ratio
#print axioms Squares.One.bounded_ratio
#print axioms Squares.One.small_ratio
#print axioms Squares.One.nearest_bound
#print axioms Squares.One.PositiveTail.transform
#print axioms Squares.One.PositiveTail.psd
#print axioms Squares.One.Active.window
#print axioms Squares.One.divide
#print axioms Squares.One.frac_sign
#print axioms Squares.One.Division.proper
#print axioms Squares.One.floor_plan
#print axioms Squares.One.FloorPlan.integral
#print axioms Squares.One.FloorPlan.affine
#print axioms Squares.One.cost_identity
#print axioms Squares.One.Optimal.nearest
#print axioms Squares.One.Active.coordinate
#print axioms Squares.One.Optimal.condition
#print axioms Squares.One.vector_list
#print axioms Squares.One.Active.attains
#print axioms Squares.One.Formula.Fits.score
#print axioms Squares.One.CandidateList.select
#print axioms Squares.One.VectorList.select
#print axioms Squares.One.radical
#print axioms Squares.One.grid_identity
#print axioms Squares.One.grid_cost
#print axioms Squares.One.grid_prune
#print axioms Squares.One.CostCover.transfer
#print axioms Squares.One.semidefinite
#print axioms Squares.One.schur
#print axioms Squares.One.Pointwise.uniform
#print axioms Squares.One.negative_vector
#print axioms Squares.One.descent_negative
#print axioms Squares.One.descent_drift
#print axioms Squares.One.parameter
#print axioms Squares.One.progressions_iff
#print axioms Squares.One.StrictMidpoint.finite
#print axioms Squares.One.fixed
#print axioms Squares.One.direction
#print axioms Squares.One.fixed_finite
#print axioms Squares.One.clear_den
#print axioms Squares.One.Formula.Fits.reindex
#print axioms Squares.One.Problem.branches
#print axioms Squares.One.Problem.Branch.behaviour
#print axioms Squares.One.glue_period
#print axioms Squares.One.Problem.attained
#print axioms Squares.One.Problem.unbounded_iff
#print axioms Squares.One.Problem.coercive_iff
#print axioms Squares.One.Problem.global_cases
#print axioms Squares.One.Sheet.Regular.trichotomy
#print axioms Squares.One.Sheet.regular_chart
#print axioms Squares.One.Sheet.regular_graph
#print axioms Squares.One.Sheet.regular_column
#print axioms Squares.One.Sheet.regular_band
#print axioms Squares.One.Sheet.Localizes.project
#print axioms Squares.One.Sheet.regular_epi
#print axioms Squares.One.PolySeq.pair
#print axioms Squares.One.PolySeq.dominated
#print axioms Squares.One.Tall.quadratic
#print axioms Squares.One.Tall.dominates
#print axioms Squares.One.Form.Sym.solve_pair
#print axioms Squares.One.Pencil.shear_eq
#print axioms Squares.One.relax_grid
#print axioms Squares.One.Pencil.Lower.top
#print axioms Squares.One.Pencil.Grid.normalize
#print axioms Squares.One.Pencil.Safe.common
#print axioms Squares.One.Pencil.Safe.corrections
#print axioms Squares.One.Pencil.along
#print axioms Squares.One.Pencil.compare
#print axioms Squares.One.Pencil.small_tail
#print axioms Squares.One.Pencil.Safe.high
#print axioms Squares.One.Pencil.Grid.positive
#print axioms Squares.One.Pencil.Safe.shift
#print axioms Squares.One.Pencil.Shift.identity
#print axioms Squares.One.Pencil.Shift.rising
#print axioms Squares.One.Pencil.Grid.law
#print axioms Squares.One.Pencil.Grid.slope_nonnegative
#print axioms Squares.One.Pencil.Grid.nondecreasing
#print axioms Squares.One.Pencil.Grid.zero
#print axioms Squares.One.Pencil.Grid.localizes
#print axioms Squares.One.Pencil.Grid.regular
#print axioms Squares.One.Pencil.Grid.trichotomy
#print axioms Squares.One.Cubic.split
#print axioms Squares.One.Cubic.Core.line
#print axioms Squares.One.Cubic.Core.slice
#print axioms Squares.One.Cubic.Core.grid
#print axioms Squares.One.Cubic.Core.transfer
#print axioms Squares.One.Cubic.pure_descent
#print axioms Squares.One.Lattice.Resolved.unbounded_iff
#print axioms Squares.One.Lattice.Resolved.coercive_iff
#print axioms Squares.One.Cubic.graph
#print axioms Squares.One.Cubic.epigraph
#print axioms Squares.One.Cubic.one_square
#print axioms Squares.One.Lattice.Resolved.biUnion
#print axioms Squares.One.Lattice.Resolved.image
#print axioms Squares.One.Lattice.substitution_degree
#print axioms Squares.One.Lattice.maps_paths
#print axioms Squares.One.Rounded.exists_on
#print axioms Squares.One.Rounded.tall
#print axioms Squares.One.Cubic.denominator
#print axioms Squares.One.Cubic.rational_square
#print axioms Squares.One.fixed_coord
#print axioms Squares.One.Sheet.regular_point
#print axioms Squares.One.Lattice.basis
#print axioms Squares.One.Lattice.push
#print axioms Squares.One.Lattice.coset
#print axioms Squares.One.Lattice.whole
#print axioms Squares.One.Lattice.halfline
#print axioms Squares.One.Lattice.generator
#print axioms Squares.One.Lattice.discrete
#print axioms Squares.One.Lattice.affine
#print axioms Squares.One.Guard.Static.finite
#print axioms Squares.One.Guard.static_case
#print axioms Squares.One.Guard.one_price
#print axioms Squares.One.Guard.integer_drift
#print axioms Squares.One.Lattice.Plane.bijective
#print axioms Squares.One.Cubic.parabola_case
#print axioms Squares.One.Guard.plane_case
#print axioms Squares.One.Guard.resolved
#print axioms Squares.One.clear_objective
#print axioms Squares.One.RationalCost.Scale.strict
#print axioms Squares.One.RationalCost.Scale.closed
#print axioms Squares.One.RationalCost.Scale.exact
#print axioms Squares.One.Guard.classification
#print axioms Squares.One.Guard.pull_val
#print axioms Squares.One.Guard.pull_cost
#print axioms Squares.One.Guard.affine_classification
#print axioms Squares.One.Guard.top_level
#print axioms Squares.One.Guard.two_axes
#print axioms Squares.One.Guard.Axes.bound
#print axioms Squares.One.Guard.Axes.lattice_lift
#print axioms Squares.One.Guard.Axes.Scaled.project
#print axioms Squares.One.Guard.Axes.Scaled.realize
#print axioms Squares.One.Guard.readings
#print axioms Squares.re_zero
#print axioms Squares.One.Joint.write_view
#print axioms Squares.One.Readings.comparison
#print axioms Squares.One.Readings.expansion
#print axioms Squares.One.Readings.finite
#print axioms Squares.One.Readings.solution_value
#print axioms Squares.One.Readings.infinite
#print axioms Squares.One.Readings.image
#print axioms Squares.One.Readings.unique
#print axioms Squares.One.Readings.fibres
#print axioms Squares.One.Readings.unbounded
#print axioms Squares.One.Readings.sublevels
#print axioms Squares.One.Guard.readings_top
#print axioms Squares.One.Readings.polynomial
#print axioms Squares.One.Readings.curve_eval
#print axioms Squares.One.Readings.curve_degree
#print axioms Squares.One.Readings.right_inverse
#print axioms Squares.One.Readings.section_iff
#print axioms Squares.One.Guard.hard_family
#print axioms Squares.One.Guard.hard_undecidable
#print axioms Squares.Pads.odd_mod
#print axioms Squares.Pads.pad_lift
#print axioms Squares.Pads.image
#print axioms Squares.Pads.finite
#print axioms Squares.Pads.unique
#print axioms Squares.Pads.infinite
#print axioms Squares.Pads.parity
#print axioms Squares.Pads.degree
#print axioms Squares.Pads.iff_odd
#print axioms Squares.Pads.price_growth
#print axioms Squares.Pads.real_degree
#print axioms Squares.Pads.exact_scale
#print axioms Squares.One.Search.jump
#print axioms Squares.One.Search.strip
#print axioms Squares.One.Search.floor_lines
#print axioms Squares.One.Search.active_rule
#print axioms Squares.One.Search.inverse_iff
#print axioms Squares.One.Search.covers_late
#print axioms Squares.One.Search.Has.sign
#print axioms Squares.One.Search.Has.live
#print axioms Squares.One.Search.Curve.ray
#print axioms Squares.One.Search.Seek.decideBy
#print axioms Squares.One.Search.Family.grid_val
#print axioms Squares.One.Search.Family.pin_val
#print axioms Squares.One.Search.Family.Layers.sound
#print axioms Squares.One.Search.Family.layers_late
#print axioms Squares.One.Search.Family.cert_iff
#print axioms Squares.One.Search.Family.positive
#print axioms Squares.One.Search.Family.threshold_exact
#print axioms Squares.One.Search.linear_drop
#print axioms Squares.One.Search.Family.below
#print axioms Squares.One.Search.Family.result
#print axioms Squares.One.Search.Family.minimum_spec
#print axioms Squares.One.Problem.Coercive.linear
#print axioms Squares.One.Search.constant_iff
#print axioms Squares.One.Search.Family.proper_iff
#print axioms Squares.One.Search.Family.improper_iff
#print axioms Squares.One.Search.Family.coercive
#print axioms Squares.One.Search.Cost.core
#print axioms Squares.One.Search.Cost.onBase
#print axioms Squares.One.Search.Cost.base_val
#print axioms Squares.One.Search.table_eq
#print axioms Squares.One.Search.Method.threshold
#print axioms Squares.One.Search.Method.below
#print axioms Squares.One.Search.Method.coercive
#print axioms Squares.One.Search.Method.result
#print axioms Squares.One.Search.Method.minimum_spec
#print axioms Squares.One.Search.Cost.graph
#print axioms Squares.One.Pencil.Grid.fibres
#print axioms Squares.One.Search.compare_clean
#print axioms Squares.One.Search.Ready.pays
#print axioms Squares.One.Search.Cost.stair_moves
#print axioms Squares.One.Search.step_exists
#print axioms Squares.One.Search.Cost.periodic
#print axioms Squares.One.Search.Cost.Periodic.clean
#print axioms Squares.One.Search.Family.homogeneous_val
#print axioms Squares.One.Search.Cost.compareAt_val
#print axioms Squares.One.Search.Cost.gap_nonneg
#print axioms Squares.One.Search.Cost.margin_moves
#print axioms Squares.One.Search.gap_ready
#print axioms Squares.One.Search.margin_exists
#print axioms Squares.One.Search.Cost.epi_iff
#print axioms Squares.One.Search.Cost.epigraph
#print axioms Squares.One.Search.Cost.oneSquare
#print axioms Squares.One.Search.Family.Diagonal.good
#print axioms Squares.One.Search.Family.fast
#print axioms Squares.One.Search.Curve.rounded
#print axioms Squares.One.Search.Cost.inhabited
#print axioms Squares.One.Search.Cost.rationalHeight
#print axioms Squares.One.Search.Cost.solveSquare
#print axioms Squares.One.Search.compiled
#print axioms Squares.One.Search.allowed_eq
#print axioms Squares.One.Search.Cost.same
#print axioms Squares.One.Search.drift_empty
#print axioms Squares.One.Search.stationary
#print axioms Squares.One.Search.low_rank_iff
#print axioms Squares.One.Search.easy
#print axioms Squares.One.Search.decidableSide_iff
#print axioms Squares.One.Search.pad_nice
#print axioms Squares.One.Search.Columns.criterion
#print axioms Squares.One.Search.cutoff_iff
#print axioms Squares.One.Search.Cylinder.complete
#print axioms Squares.One.Search.Cylinder.plan
#print axioms Squares.One.Search.staticPlan
#print axioms Squares.One.Search.Half.plan
#print axioms Squares.One.Search.Half.complete
#print axioms Squares.One.Search.Parabolic.fits
#print axioms Squares.One.Search.Parabolic.complete
#print axioms Squares.One.Search.guardPlan
#print axioms Squares.One.Search.guardMethod
#print axioms Squares.One.Search.solveGuard
#print axioms Squares.One.Search.prepare
