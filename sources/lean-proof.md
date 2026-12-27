# Correspondence with the written proof

> This package omits the external script described here.

All thirteen claims have proofs in the namespace `ThreeGatesForRealThreeQubitConversion`.
The module column gives file names within that directory. In the polynomial
projection rows, helper names belong to the nested namespace `QE`.
A row marked **replaced** describes the argument used in place of a step of
the written proof. Prior work in the introductory paragraphs supplies context.
No literature theorem is an assumption.

Throughout the circuit arguments the endpoints are signed real unit vectors
unless the row discusses an unnormalized input. A line is an ordered labeling
A, B, C. Its two edges are encoded by C and A in that order. Circuit equality
includes sign. Letters K and D refer to products of two rotations and the
two-qubit CZ matrix, respectively. The matrix trace pairing in Lean omits the
factor 1/4, which has no effect on either vanishing condition.

## Circuit model and sections 1–2

| Written step | Modules | Lean argument |
|---|---|---|
| Setup, labeling and composition | Gates | `bit_mul`, `bit_swap`, `layer_add`, `layer_order` and `layer_exists` give the rotation calculus. `join` concatenates words and `backwards` reverses them. `read_bit` and `read_cz` transport the two gate types through a change of coordinates. |
| Setup, action on slices | Slices | `slice_A`, `slice_BC`, `slice_cz` and `slice_layer` implement the right inverse rotation on A and left BC actions. `one_matrix` is the exact one-slot translation. `repeated_matrix` sends a two-BC circuit to an oriented left matrix and a right rotation. |
| §1, skew basis, products and orientation | Four, Skew, Affine | **Replaced** by `K_oriented`, `D_orth`, `Ddet`, `P_props`, `Q_props`, `pf_P`, `pf_Q`, `skew_conj` and `classify`. An orthogonal skew matrix of Pfaffian −d with d² = 1 has the three-coordinate form `form d` with squared coordinate sum one. This handles the required conjugates without proving the full multiplication table or the exponential generation argument. `Pcoords` and `Qcoords` handle positively oriented frame changes. |
| §1, independent turns of the equators | DoubleCoset | **Replaced** by `KP` and `KQ`, which compute the conjugates of P and Q by K(s,t)D using 2t and 2s respectively. `ipP` and `ipQ` read out the corresponding trace coordinates in their respective forms. |
| §1, common centralizer and recovery of rotations | Central, Products | **Replaced** by `fixed_iff`, `comm_columns`, `comm_ext`, `fixed_column`, `factor_slice` and `centralizer`. For an orthogonal matrix fixing both axes by conjugation these give a product of rotations by determining it from a column. `K_comm_P` and `K_comm_Q` give commutation in the other direction. |
| §1 (1), polar construction, poles and right factor | Spinors | **Replaced** by direct synthesis on the two columns needed here. `intertwine` treats equal-length pure imaginary quaternions including antipodes. `matchPair` matches orthogonal pairs of equal corresponding lengths with first length nonzero by common unit left and right multipliers. `eulerI`, `eulerJ`, `col_bc` and `col_inner` implement those multipliers in `synthesize` with exactly two BC slots. This bypasses a general factorization of every SO(4) matrix. |
| §1 (2), one-slot double coset | DoubleCoset | `single_props` gives orthogonality, determinant −1 and both zero traces from membership in KDK. `single_of_traces` proves the converse using the two independent angles and centralizer. |
| §2, eigenvalues and ordered diagonalization | Expectations, Matching, Slices | `col_norm`, `col_diff` and `col_cross` express the sum and difference of squared lengths and twice the cross term. `radius_formula` and `radius_sq` identify the gap using the two expectations. `diagonalize` gives a locally equivalent unit tensor with expectations (r,0), hence ordered squared lengths (1±r)/2. `radius_le` bounds r by one. |
| §2, oriented completion, including degeneracies | Slices, Matching | **Replaced** by `model_state`, `repeat_sufficient`, `repeated_matrix`, `frame_eq` and `frame_exists`. Matching the diagonal model to a unit input supplies an oriented frame, including when one length vanishes or both agree. |
| §2, two BC gates | Matching, Expectations, Short | `repeat_sufficient` uses the quaternion construction after diagonalization. `radius_layer` and `radius_bc` yield `spectator` for words entirely on BC. The first equivalence of `two_criteria` combines these implications. |
| §2 (3), direction choices and effect of AB | Gates, Expectations, Matching | `circle` supplies an angle for each unit pair, so using half the angle of (n₁,−n₂) covers each direction. `axis_unit`, `spin_rot`, `ab_conj` and `initial_components` implement the two double-angle projections. `first_ab` absorbs the C rotation into the suffix. `initial_iff` equates the radius constraint to admissibility for the chosen angles. |
| §2, projection and largest eigenvalue | Spectrum | **Replaced** by `max_proj` (upper bound, attainment and zero), `peak_fixed`, `peak_angle` and `peak_limit`. These maximize the squared expression directly and give the larger-root formula in `spectralLimit`. `gain_range` proves the equivalence for any requested square by continuity in two angles, including zero. |
| §2 (4), lowering the gap and reaching larger feasible gaps | Spectrum, Gates | **Replaced** by `limit_lower`, which bounds the initial squared radius by the spectral limit, and the full range argument. `forward_iff`, `backwards` and `spectral_criteria` give both exact thresholds. `ordered_conversion` covers both weak orders and the two-slot tie. `upper` selects a word on the supplied line. |

## Section 3

| Written step | Modules | Lean argument |
|---|---|---|
| Y basis, conjugates, weights and Hadamard inversion | Phase | **Replaced** by expansion on just the four selected coordinates. `coord_weight` gives each squared modulus as the squared input norm minus the sum of the three products of `coeffs` with the YY values. The coefficients are the negatives of the signs. `coord_ext` recovers the tensor from the four complex values. |
| Local action and phase matching | Phase, Local, Sharp | `coord_step`, `coord_layer`, `shift_sum`, `product_layer` and `yy_layer` give the transformation and invariants. `lift_phase` and `shift_solve` realize shifts summing to zero. `phases_solve` adjusts a missing coordinate among the first three or cancels their nonzero factors to get the fourth. `zero_criterion` combines both directions. |
| Orientation example, reflections and signs | Orientation | `incident_sign` negates the incident YY values for one Z. For three Zs, `reflected_norm`, `reflected_yy`, `reflected_marginal` and `reflected_det` cover the norm, correlations, expectations and unit-input marginal determinants. `reflected_pen` and `reflected_cayley` use the middle-bit pencil and its discriminant. `reflected_coord` and `reflected_product` give conjugation. `raw_phase` computes 40272 + 2304i for √204 times the sample source. `phase_scale` and `orientation_witness` exclude the empty word to its three-Z reflection. |
| One BC, separated A | RankOne | `signed_angles` and `pair_normal` give signed diagonal coordinates. `cnot_action` uses a conjugating rotation with equal sine and cosine. `pair_transfer` connects the diagonal forms with one slot. `single_K` absorbs outer rotations and `rank_one` treats equal radii one. |
| One BC, two positive lengths | FrameTest, Stabilizer | `frame_transport` changes to model coordinates for equal radii. For 0 ≤ r < 1, `stabilizes` forces r = 0 or sin u = 0. `normalize_sign` and `single_neg` handle the latter sign. `complement`, `finish_block`, `block_result`, `W_props` and `model_commute` handle the negative-determinant block and the allowed first-plane rotation. |
| Trace test and independence from frames | FrameTest, Short | `frame_iff` works for any two allowed frames at equal radii below one. `one_exact` and `one_criterion` include the separated case, necessity of equal radii and existence of frames in the two-column case. |
| Trace coefficients and block rules | Affine | `ip_conj`, `form_inner`, `block_0` and `block_1` give `affine_traces` for oriented frames. The first trace uses v+u and the second v−u. The formulas give coefficients directly. |
| Linear systems intersecting circles, including singular cases | CircuitSigns, Scalar, Short | **Replaced** by projecting the polynomial constraints on actual gate rotations. `QE.word_branches` applied to the one-slot word and `one_exact` give a finite sign test without a nonsingularity requirement. |
| Distinct pair and lifts | Matching, Short | `first_ab` retains angles themselves, so no quotient by choices of lifts is needed. `initial_iff`, `spectator` and `one_exact` give the second equivalence of `two_criteria`. |
| Distinct pair, nonzero projection, kernel directions and zero T | CircuitSigns, Scalar | **Replaced** by `QE.rotate_stable`, `QE.layer_stable`, `QE.word_stable` and `QE.word_branches`. Sine and cosine range over the entire real unit circle. For each word a fixed finite branch list works at every value of the extra scalar. `scalar_reduction` applies this to the four tests, retaining the radius-mismatch condition on the distinct test. |
| Circle chart, missed point, half angles, radical and denominator handling | Jump, Index, Param, Query, Patterns, Projection, Eliminate, Scalar | **Replaced** by the sign projection argument detailed below. It eliminates gate variables without algebraic formulas for frames or square roots. `QE.expand_eval`, `QE.Obs.project`, `QE.eval_spec`, `QE.atomList_iff` and `QE.to_branches` connect projection to rational polynomial lists with strict or weak signs. |
| Algebraic specialization and root sampling | Roots | `specialized_lift` and `algebraic_root` handle algebraic coefficients and roots of nonzero specializations. `cell_algebraic` and `cell_samples` cover roots and every gap, including unbounded gaps. `sign_transfer` transports strict negativity and nonpositivity. `finite_root_test` proves existence of an algebraic sample and correctness for every covering sample. |
| Taking the minimum | Short, Spectrum | `accepts_word` relates acceptance to word existence below three. `first_success` uses `upper` to include the fallback count three. |

### Polynomial projection

Here `Obs` means that finitely many rational polynomial signs in the parameters
determine a function. The proof uses the following chain of results in `QE`.

| Step | Modules | Lean argument |
|---|---|---|
| One-sided signs | Jump | `right_side`, `left_side`, `top_sign` and `bot_sign` control signs locally and at both tails. `telescope` sums jumps on a finite set outside which they vanish. |
| Sign sums on distinct roots | Index | `loc_rules`, `idx_add` and `idx_recip` give the remainder and reciprocity rules. `loc_query` and `query` give the sum of signs of q at the distinct roots of p as half the index sum for denominator p and numerator p′q. |
| Parameter-dependent degrees | Param, Query | `erase_spec` handles a vanishing leading coefficient. `idx_scale` and `drop_spec` preserve the index in the nonzero branch using square scaling. `drop_lt`, `observe_ends` and `observe_index` support the recursive determination by signs. |
| Simultaneous signs at roots | Patterns | `flag_poly` expresses the indicator of a sign by a quadratic in that sign. `obs_count` handles weighted counts and `obs_root` detects realization at a root in the finite root set. |
| All real witnesses | Projection, Eliminate | `same_val` transfers a sign within a root cell. `probe` uses roots, derivative roots in bounded gaps and the two tails. `observe_realizes` uses products over subsets to accommodate identically zero specializations. `Obs.project` eliminates one existential real variable. |

## Section 4

| Written step | Modules | Lean argument |
|---|---|---|
| YY and the determinant pencil | Sharp, Orientation | `J_act`, `J_layer` and `yy_layer` give invariance. `yy_pencil` gives −2 times the sum of slice determinants for the middle bit in standard order. The preparation construction is transported to other labelings by `lift_word` in Preparation. |
| Product slices after a short preparation | Sharp | **Replaced** by `ket_sep`, `keep_act`, `keep_layer`, `keep_cz` and direct expansion in `after_last`. A separated label before the final CZ implies some zero YY afterward. `zero_short` covers all words of length at most two from 000. |
| Traceless pencil and choice of axes | Products | **Replaced** by `switches_sign` and `prepare_pencil`. For a zero sum of slice determinants, rotating the middle bit by a quarter turn exchanges the two determinant values. Continuity supplies a zero and the sum stays zero. |
| Conditional factors and construction | Products | `factor_slice` includes zero slices. `branch_norm`, `cz_pair`, `branch_rotate`, `branch_build` and `prepare_slices` realize both conditional factors on the word 21,10 for unit inputs with both middle slice determinants zero. |
| Undoing the third gate | Products, Preparation | **Replaced** by `last_angle`, which uses a quarter-turn sign change of the pencil for each possible last edge. `prepare_standard` reverses this step. `lift_layer`, `lift_word`, `ket_read` and `line_for` allow any distinct first two edges. |
| Repeated prefix, W and counts | Sharp, Preparation | **Replaced** prefix compression by preservation of separation and `after_last`. `w_yy` gives 2/3 on every edge. `universal_iff` and `preparation_words` give the characterization, 18 of 27 triples, and all six triangles. `real_line_conversion` combines the line bound with the unrestricted W obstruction. |
| Strict W neighborhood | Region | **Replaced** the general operator estimate by `yyOp_dot`, `dot_bound` and the one-sided bound `yy_bound` for unit vectors. `replay` supplies a second output with preserved cross term and squared norm. `distance_three_region` combines the two differences through the target for the strict 1/3 bound. |
| Two sign changes and strict mismatches | Sanity, TwoRegion | `Sanity.converts_yes` uses zero angles and edges 21,10. **Replaced** the tabulated scaled determinants by `gap_ne` on all three squared expectation lengths. `gap_cont` and `nearby` give persistence. |
| Seven derivatives and radial column | Differential, OpenMap | **Replaced** the integer determinant calculation by direct kernel elimination. `atBase.step`, `atBase.flip` and `path10_diff` differentiate the chart with seven factors I+tJ on the chosen labels and one scalar 1+t. `no_kernel` proves injectivity at zero source variation by solving the eight linear equations. |
| Neighborhood for pairs | OpenMap, TwoRegion | `chart_open` uses the source component, finite-dimensional surjectivity and `HasStrictFDerivAt.map_nhds_eq_of_surj`. `ray.step`, `ray.gate` and `ray_chart` realize the scaled outputs. `ray_exact` absorbs a possible minus sign for unit endpoints. `dist_bound` and `distance_two_region` give exact cost two throughout a positive sum-metric neighborhood. |
| Almost-everywhere consequence | Frequency | `exclude_cost` and `costs_not_ae` exclude each of costs two and three as an almost sure value under any measure positive on every nonempty relative open set of pairs. |

The companion script named at the end of `proof.md` is the external script in the
record of the finding. It checks identities and examples exactly and then builds
circuits numerically and compares their signed outputs. It is not part of this
package and is separate from the mathematical claims. Lean proves existence
and equivalences using exact arithmetic and analysis. The package does not
implement numerical synthesis or executable root isolation.
