# Three gates for real three-qubit conversion

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

For each labeled line and each ordered pair of real three-qubit unit vectors, single-qubit rotations and at most three controlled-Z gates give exact equality including sign. The gate order may depend on the pair. Conversion from 000 to W requires three gates even with all pairs available. The formalization also gives exact tests for shorter words and classifies the 18 universal three-gate preparation words out of 27. That classification follows from results of an earlier note led by J.-P. Bruneton.

The [finding](https://mathdiscoveries.org/results/three-gates-for-real-three-qubit-conversion) extends the preparation problem in
[Perdomo, Castaneda and Vogeler](https://arxiv.org/abs/2201.03724). The [Open Quantum Problems note](https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf)
already gives the three-gate preparation bound from 000. Here the source can be any signed real unit vector.

## Circuits

The basis order is 000 through 111. The three labels are numbered from the right.
A line assigns labels to A, B and C. An edge is encoded by the label it omits.
A CZ gate negates an amplitude exactly when both incident bits are one.
A word lists the CZ gates in time order. Independent single-qubit rotations
of arbitrary real angles are free before, between and after them.
There are no reflections, physical permutations, ancillary systems or measurements.

For an ordered pair, compare the gaps between the two eigenvalues of the reduced
density matrices on A. If the gap decreases, use AB, BC, BC. If it increases,
reverse the construction from the other endpoint. Equal gaps need at most two
BC gates. The lower bound uses the normalized positive superposition W of the
three single excitations. Each output from 000 with at most two CZs has a zero
YY correlation, while all three for W equal 2/3.

## Scope and verified claims

The namespace is `ThreeGatesForRealThreeQubitConversion`. All 13 compared theorems are proved without external hypotheses.

1. `real_line_conversion` — Every pair of signed real unit tensors admits conversion on each prescribed line with at most three CZs. No word of length at most two sends 000 to W even with unrestricted edges.
2. `ordered_conversion` — For signed real unit tensors on any labeled line ABC, AB,BC,BC works if the A radius does not increase. BC,BC,AB works if it does not decrease. BC,BC works at equality.
3. `spectral_criteria` — For signed real unit tensors on any line ABC, AB,BC,BC works exactly when the squared target A radius is at most the source spectral limit. The reverse word has the criterion with endpoints exchanged.
4. `distance_three_region` — The centers 000 and W are normalized. For real unit endpoints at summed Euclidean distance strictly below 1/3 from this pair the unrestricted minimum is three.
5. `distance_two_region` — The displayed sample pair is normalized and has a positive neighborhood in the sum metric on real unit endpoints throughout which the unrestricted minimum is two.
6. `zero_criterion` — For signed real unit tensors the empty CZ word works exactly when all three signed YY correlations and the complex product agree.
7. `one_criterion` — For signed real unit tensors on any line ABC, one BC gate works exactly when the A radii agree and either equal one or are below one with a successful frame trace test. In the latter radius range with equal radii, frames exist and every allowed frame pair gives the same decision.
8. `affine_traces` — For positively oriented orthonormal frames the two traces are affine in cosine and sine of v+u and v−u respectively for all real u and v.
9. `two_criteria` — For signed real unit tensors on any line ABC, BC,BC works exactly at equal A radii. AB,BC works exactly when the two initial angles satisfy the direction constraint and the remaining BC test for some choice of those angles.
10. `scalar_reduction` — Each labeling admits uniform finite polynomial branches for signed real unit endpoints. The local, single and repeated tests use scalar zero. When every spectator radius differs, the distinct test is equivalent to existence of a passing scalar.
11. `finite_root_test` — For algebraic real unit endpoints and any finite branch list the specialized coefficients are algebraic. A finite algebraic sample covering roots of nonzero polynomials and gaps exists. Every covering sample suffices for the existential sign test.
12. `first_success` — For signed real unit tensors and a natural number n, unrestricted cost n is equivalent to n at most three, rejection at every smaller count and acceptance at n if n is below three.
13. `preparation_words` — Of the 27 ordered CZ triples, exactly the 18 whose first two edges differ prepare every real unit target from 000 with rotations. These include all six triangles.

The sample pair for `distance_two_region` is (1,2,3,4,5,6,7,8) and
(1,2,3,−4,5,6,−7,8), each divided by √204.
See [the mathematical statements](sources/target.md) and
[the proof correspondence](sources/lean-proof.md) for details.

## Building the library

Lean and Mathlib are pinned to v4.35.0. With the dependencies available, run

```sh
lake build
lake build ThreeGatesForRealThreeQubitConversion.Verify
```

`Challenge.lean` contains the formal specification with proof placeholders.
`Solution.lean` imports the proved library. `comparator.json` lists the 13 names.
`ThreeGatesForRealThreeQubitConversion/Sanity.lean` contains concrete witnesses and tests.
`ThreeGatesForRealThreeQubitConversion/Verify.lean` prints the axioms of all 448 public library theorems, including the 13 compared results.
They use only `propext`, `Classical.choice` and `Quot.sound`.
The code is distributed under the [Apache 2.0 license](LICENSE).

## Prior work and background

- Žnidarič, Giraud, Georgeot, [Optimal number of controlled-NOT gates to generate a three-qubit state](https://doi.org/10.1103/PhysRevA.77.032320), Phys. Rev. A 77, 032320. Complex states, with four gates between any two.
- Iten, Colbeck, Kukuljan, Home, Christandl, [Quantum circuits for isometries](https://doi.org/10.1103/PhysRevA.93.032318), Phys. Rev. A 93, 032318
- Grigoryan, Gomez, Agaian, [A novel approach to state-to-state transformation in quantum computing](https://doi.org/10.3390/info16080689), Information 16, 689
- Lee, Kim, [Three-qubit-state preparation: Classification and explicit circuits](https://doi.org/10.1103/5bw6-339b), Phys. Rev. A 113, 062444
- Basu, Pollack, Roy, [Algorithms in real algebraic geometry](https://doi.org/10.1007/3-540-33099-2), Springer 2006
- Perdomo, Castaneda, Vogeler, [Preparation of three-qubit states](https://doi.org/10.1142/S0219749924500461), Int. J. Quantum Inf. 23, 2450046
- Perdomo, Castaneda, Vogeler, [Preparation of 3-qubit states](https://arxiv.org/abs/2201.03724)
- Jean-Philippe Bruneton and contributors, [Every real three-qubit state can be prepared with rotations and three CZ gates](https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf)
- Žnidarič, Giraud, Georgeot, [How many CNOT gates does it take to generate a three-qubit state?](https://arxiv.org/abs/0711.4021), preprint of the first entry (arXiv:0711.4021)
- Giraud, Žnidarič, Georgeot, [Quantum circuit for three-qubit random states](https://arxiv.org/abs/0903.4109) (arXiv:0903.4109)
- Plesch, Brukner, [Quantum-state preparation with universal gate decompositions](https://arxiv.org/abs/1003.5760) (arXiv:1003.5760)
- Williamson, Ericsson, Johansson, Sjöqvist, Sudbery, Vedral, Wootters, [Geometric local invariants and pure three-qubit states](https://arxiv.org/abs/1102.4222) (arXiv:1102.4222)
- Wei, Di, [Decomposition of orthogonal matrix and synthesis of two-qubit and three-qubit orthogonal gates](https://arxiv.org/abs/1203.0722) (arXiv:1203.0722)
- Wootters, [The rebit three-tangle and its relation to two-qubit entanglement](https://arxiv.org/abs/1402.2219) (arXiv:1402.2219)
- Iten, Colbeck, Kukuljan, Home, Christandl, [Quantum circuits for isometries](https://arxiv.org/abs/1501.06911) (arXiv:1501.06911)
- Sun, Fei, Wang, [On Local Unitary Equivalence of Two and Three-qubit States](https://arxiv.org/abs/1707.03934) (arXiv:1707.03934)
- Perdomo, Leyton-Ortega, Perdomo-Ortiz, [Entanglement types for two-qubit states with real amplitudes](https://arxiv.org/abs/1903.01940) (arXiv:1903.01940)
- Perdomo, [Partition of 3-qubits using local gates](https://arxiv.org/abs/1904.01999) (arXiv:1904.01999)
- Latour, Perdomo, [Four qubits generated by Clifford gates](https://arxiv.org/abs/2004.08720) (arXiv:2004.08720)
- Perdomo, Ratcliffe, [Controlled not connectivity in the Clifford group](https://arxiv.org/abs/2008.04714) (arXiv:2008.04714)
- Latour, Perdomo, [Five-qubit states generated by Clifford gates](https://arxiv.org/abs/2210.17034) (arXiv:2210.17034)
- Friedrich, Pinto, Starke, Maziero, [Preparing general mixed quantum states on quantum computers](https://arxiv.org/abs/2402.04212) (arXiv:2402.04212)
- Kristjuhan, Berry, [Quantum phase estimation with optimal confidence interval using three control qubits](https://arxiv.org/abs/2601.16474) (arXiv:2601.16474)
- Lee, Kim, [Three-qubit-state preparation: Classification and explicit circuits](https://arxiv.org/abs/2603.00845) (arXiv:2603.00845)
- Sudbery, [On local invariants of pure three-qubit states](https://arxiv.org/abs/quant-ph/0001116) (arXiv:quant-ph/0001116)
- Acín, Andrianov, Costa, Jané, Latorre, Tarrach, [Generalized Schmidt Decomposition and Classification of Three-Quantum-Bit States](https://arxiv.org/abs/quant-ph/0003050) (arXiv:quant-ph/0003050)
- Zha, Zhang, [LU transformation invariant operators and LU transformation invariant](https://arxiv.org/abs/quant-ph/0702046) (arXiv:quant-ph/0702046)
- Friedrich, Pinto, Starke, Maziero, [Preparing general mixed quantum states on quantum computers](https://doi.org/10.1007/s11128-026-05299-7) (doi:10.1007/s11128-026-05299-7)
- Nielsen, Chuang, [Quantum Computation and Quantum Information: 10th Anniversary Edition](https://doi.org/10.1017/cbo9780511976667) (doi:10.1017/cbo9780511976667)
- Perdomo, [Canonical representation of three-qubit states with real amplitudes](https://doi.org/10.1088/1751-8121/ac2e27) (doi:10.1088/1751-8121/ac2e27, arXiv:2012.14031)
- Lee, Kim, [Three-qubit-state preparation: Classification and explicit circuits](https://doi.org/10.1103/5bw6-339b) (doi:10.1103/5bw6-339b)
- Perdomo, [Clifford 3-qubit states](https://doi.org/10.1142/s0219749920500045) (doi:10.1142/s0219749920500045)
- Kristjuhan, Berry, [Quantum phase estimation with optimal confidence interval using three control qubits](https://doi.org/10.22331/q-2026-08-19-2193) (doi:10.22331/q-2026-08-19-2193)
- Gomez, Grigoryan, [A Unified Benchmark for Exact Dense Quantum State Preparation](https://doi.org/10.3390/info17111148) (doi:10.3390/info17111148)

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
