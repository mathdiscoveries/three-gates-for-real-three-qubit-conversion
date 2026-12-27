# Formalization status

All 13 compared theorems are proved. There are no remaining barriers, external hypotheses or open problem assumptions.
The proof library uses only `propext`, `Classical.choice` and `Quot.sound`.
The placeholders in `Challenge.lean` belong to the separate specification.

| Number | Compared theorem in `ThreeGatesForRealThreeQubitConversion` | Proof module | Status |
|---|---|---|---|
| 1 | `real_line_conversion` | `Sharp` | Proved |
| 2 | `ordered_conversion` | `Spectrum` | Proved |
| 3 | `spectral_criteria` | `Spectrum` | Proved |
| 4 | `distance_three_region` | `Region` | Proved |
| 5 | `distance_two_region` | `TwoRegion` | Proved |
| 6 | `zero_criterion` | `Local` | Proved |
| 7 | `one_criterion` | `Short` | Proved |
| 8 | `affine_traces` | `Affine` | Proved |
| 9 | `two_criteria` | `Short` | Proved |
| 10 | `scalar_reduction` | `Scalar` | Proved |
| 11 | `finite_root_test` | `Roots` | Proved |
| 12 | `first_success` | `Short` | Proved |
| 13 | `preparation_words` | `Preparation` | Proved |

`ThreeGatesForRealThreeQubitConversion/Verify.lean` prints the axioms of the library theorems in this table.
The finite sign test is a mathematical existence and equivalence result. The package supplies no executable root isolator.

## Prior results

Perdomo, Castaneda and Vogeler (arXiv:2201.03724, doi:10.1142/S0219749924500461) prepare every real three-qubit state with four controlled-Z gates and conjecture that some states need four. The Open Quantum Problems note led by Jean-Philippe Bruneton refutes the conjecture with three gates and gives the exact preparation costs. Žnidarič, Giraud and Georgeot (doi:10.1103/PhysRevA.77.032320) convert between complex three-qubit states with four controlled-NOT gates. None of these results is assumed in the library.
