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
