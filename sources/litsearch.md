# Search log

> This package omits the external script described here.

Claim: Three controlled-Z gates are optimal for converting between real three-qubit states on a line
Pod: arxiv-2201-03724-preparation-of-3-qubit-states-disprove; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-24T14:25:24Z | arxiv |  |  | all:"three-qubit" AND (all:"controlled-Z" OR all:"real amplitudes") | 22 | 10 | records/20261224T142524Z-arxiv-all-three-qubit-and-all-controlled-z-or.json |
| 2026-12-24T14:25:33Z | hexagon |  |  | real three-qubit states controlled-Z conversion | 0 | 0 | records/20261224T142533Z-hexagon-real-three-qubit-states-controlled-z-con.json |
| 2026-12-24T14:25:34Z | datacite |  |  | Perdomo AND (conjecture OR qubit OR controlled-Z) | 32 | 10 | records/20261224T142534Z-datacite-perdomo-and-conjecture-or-qubit-or-contr.json |
| 2026-12-24T14:25:42Z | datacite |  |  | Bruneton AND (qubit OR CZ) | 0 | 0 | records/20261224T142542Z-datacite-bruneton-and-qubit-or-cz.json |
| 2026-12-24T14:25:50Z | oeis |  |  | three qubit Clifford states | 1 | 1 | records/20261224T142550Z-oeis-three-qubit-clifford-states.json |
| 2026-12-24T14:25:52Z | scholar | arxiv-2201-03724-preparation-of-3-qubit-states-disprove | novelty | "three qubits" orthogonal group double cosets real state synthesis SO(2) controlled Z |  | 10 | records/20261224T142552Z-scholar-three-qubits-orthogonal-group-double-cos.json |
| 2026-12-24T14:25:55Z | core | arxiv-2201-03724-preparation-of-3-qubit-states-disprove | novelty | three qubit orbit graph diameter local gates entanglement CNOT distance | 23512708 | 10 | records/20261224T142555Z-core-three-qubit-orbit-graph-diameter-local-g.json |
| 2026-12-24T14:26:13Z | datacite |  |  | (Perdomo OR Castaneda OR Vogeler) AND (three-qubit OR 2201.03724) | 4 | 4 | records/20261224T142613Z-datacite-perdomo-or-castaneda-or-vogeler-and-thre.json |
| 2026-12-24T14:26:18Z | datacite |  |  | A401691 OR ("three-qubit" AND "controlled-Z" AND real) | 1 | 1 | records/20261224T142618Z-datacite-a401691-or-three-qubit-and-controlled-z.json |
| 2026-12-24T14:26:22Z | arxiv |  |  | (au:Perdomo OR au:Castaneda OR au:Vogeler) AND (ti:qubit OR ti:qubits) | 6 | 6 | records/20261224T142622Z-arxiv-au-perdomo-or-au-castaneda-or-au-vogeler.json |
| 2026-12-24T14:26:24Z | arxiv |  |  | all:"three-qubit" AND (all:"CNOT distance" OR all:"real three-qubit" OR all:"three-qubit-state preparation") | 3 | 3 | records/20261224T142624Z-arxiv-all-three-qubit-and-all-cnot-distance-or.json |
| 2026-12-24T14:27:14Z | arxiv |  |  | all:"three-qubit states" AND (all:"transform" OR all:"CNOT gates") | 22 | 10 | records/20261224T142714Z-arxiv-all-three-qubit-states-and-all-transform.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | github | https://github.com/jpbruneton/open_quantum_problems/blob/559757915cbfe4dc40a15c0fe69ee64d5377bc06/research/entries/real-three-qubit-states-three-cz/manuscript/real-three-qubit-states-three-cz.tex | Every real three-qubit state can be prepared with rotations and three CZ gates | relative | § Scope: “composing two preparations gives six” — source fixed to 000. |
| C2 | web | https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf | Every real three-qubit state can be prepared with rotations and three CZ gates | relative | §§7–9: “Whether the triangular arrangement alone reaches every real state is not settled here” — alternating line preparation proved, rank alone for triangle. |
| C3 | web | arXiv:2201.03724v1, pp. 2–3 and 11. At most four real CZ universally, three for Δ ≥ 0. Published as doi:10.1142/S0219749924500461. | Preparation of 3-qubit states | relative | Conclusion: “the question if four is the least amount of controlled-Z gates needed to prepare any real 3-qubit state remains open.” |
| C4 | web | doi:10.1088/1751-8121/ac2e27. Three local rotations reduce support to five real coefficients. | Canonical representation of three-qubit states with real amplitudes | relative | arXiv:2012.14031 p.1: “it is not known if any pair of 3-qubit states can be connected” with three CZ. Five-term normal form, no conversion bound. |
| C5 | web | doi:10.1142/S0219749920500045, arXiv:1904.01999. 480 real Clifford vectors in six local orbits, counting signs separately. | Clifford 3-qubit states | relative | §3: “the maximum distance remain being 3” even all-to-all for local real Clifford gates, also three on line. Finite alphabet and census. |
| C6 | web | arXiv:0711.4021. Three CNOTs from a product, two from GHZ with unrestricted local unitaries. | Optimal number of controlled-NOT gates to generate a three-qubit state | relative | p.4: “for three qubits on a line, still only 4 CNOTs are enough” via GHZ, general local unitaries. |
| C7 | web | arXiv:0903.4109. Three CNOTs and 15 elementary rotations including Z rotations. | Quantum circuit for three-qubit random states | relative | Abstract: “three CNOT gates and fifteen single qubit elementary rotations” for random generation, includes phases. |
| C8 | web | arXiv:1501.06911. Cites one and three CNOTs for two and three qubits with general local gates. | Quantum circuits for isometries | relative | Table discussion: “The counts for state preparation (m = 0) on two and three qubits are taken from [18]” — fixed input. |
| C9 | web | arXiv:1003.5760. Nine CNOTs for four qubits with general local gates. | Quantum-state preparation with universal gate decompositions | relative | Four-qubit circuit: “9 C-NOT gates for the entire quantum state preparation circuit” — different size and local group. |
| C10 | web | arXiv:quant-ph/0003050. Five product terms in local bases, allowing complex phases. | Generalized Schmidt Decomposition and Classification of Three-Quantum-Bit States | relative | “local bases which allow one to build a set of five” product states — unitary canonical form. |
| C11 | github | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/aaronson-2015-qe-cheat-sheet/TARGET.md | aaronson-2015-qe-cheat-sheet | irrelevant | TARGET heading “Exact Quantum Query Complexity Lower Bound for Cheat-Sheet Functions ($Q_E(f_{\mathrm{CS}_\phi})$)” — different problem and cost model. |
| C12 | github | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/ambainis-0903.1291-nand-zero-error/TARGET.md | ambainis-0903.1291-nand-zero-error | irrelevant | TARGET heading “Zero-Error Quantum Query Complexity of Regular Balanced NAND Formulas (Ambainis–Childs–Le Gall–Tani 2009)” — different problem and cost model. |
| C13 | github | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/btv01-0101133-rev-sim-tradeoff/TARGET.md | btv01-0101133-rev-sim-tradeoff | irrelevant | TARGET heading “Buhrman–Tromp–Vitányi (2001) — Time-Space Tradeoffs for Reversible Simulation of Irreversible Turing Machines” — different problem and cost model. |
| C14 | github | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/cfhmsw-1105.0791-cra-unbounded/TARGET.md | cfhmsw-1105.0791-cra-unbounded | irrelevant | TARGET heading “Complexity of Connected Range Assignment (`CRA`) with Unbounded Radii” — different problem and cost model. |
| C15 | github | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/ito-2008-weighted-matching-reconfig/TARGET.md | ito-2008-weighted-matching-reconfig | irrelevant | TARGET heading “Complexity of Weighted Matching Reconfiguration (TAR Rule)” — different problem and cost model. |
| C16 | arxiv | arXiv:2603.00845, doi:10.1103/5bw6-339b. Table I lists 0, 1, 2, 3, 4 CNOTs for separable, biseparable, SS, SE, EE. | Three-qubit-state preparation: Classification and explicit circuits | relative | “standard Z–Y–Z form” with phases and fixed initial product state. Counts are construction costs. |
| C17 | arxiv | arXiv:2601.16474, doi:10.22331/q-2026-08-19-2193. Eight rotations for a three-qubit preparation step. | Quantum phase estimation with optimal confidence interval using three control qubits | relative | “eight rotations because it performs a three-qubit state preparation” cites [65,66] for an MPS subroutine. |
| C18 | arxiv | arXiv:2402.04212, doi:10.1007/s11128-026-05299-7 | Preparing general mixed quantum states on quantum computers | relative | “arbitrary random density matrices spanning one, two, and three qubits” via eigenvalue and eigenvector encoding. Citation [35] in background. |
| C19 | arxiv | arXiv:2510.18208 | Near-optimal Prediction Error Estimation for Quantum Machine Learning Models | irrelevant | Proposition 1 uses “two-qubit amplitude-encoding circuits [71]” for learning. |
| C20 | datacite | doi:10.5281/zenodo.25097677 | Adaptation Through Resistance (Ryder) | irrelevant | “The Evidential Integrity of Algorithmic Authority” concerns human oversight. |
| C21 | datacite | doi:10.5281/zenodo.25185250 | Adaptation Through Resistance (Ryder, second record) | irrelevant | “Human Resistance and Conditional Mandate Activation” concerns AI governance. |
| C22 | datacite | doi:10.5281/zenodo.23474853 | Boundary Mapping and Equivalent Reformulation of the Axiomatic Bridging for Yau’s First Eigenvalue Conjecture | irrelevant | “第一非零 Laplace-Beltrami 特征值” concerns minimal hypersurfaces. |
| C23 | datacite | doi:10.5281/zenodo.23595371 | The NEXUS Quantum Compiler Mathematical-Space Execution and Constrained Molecular Folding | irrelevant | “legal molecular transformations” in folding applications. |
| C24 | web | doi:10.1017/cbo9780511976667 | Quantum Computation and Quantum Information: 10th Anniversary Edition | relative | Cambridge contents §4.5.2 “Single qubit and CNOT gates are universal” concerns universality without the real local restriction or the budget. |
| C25 | arxiv | arXiv:1903.01940. One CZ for arbitrary real two-qubit pairs. | Entanglement types for two-qubit states with real amplitudes | relative | “any pair of two-qubit states with real amplitudes” — smaller system. |
| C26 | datacite | arXiv:2008.04714. 20 two-qubit Clifford operator orbits of 4608 elements each. | Controlled not connectivity in the Clifford group | relative | “splits C2 into 20 orbits” of operators. |
| C27 | arxiv | arXiv:2004.08720. 293760 four-qubit Clifford vectors, at most three CNOTs, at most five for real Clifford pairs with real Clifford locals. | Four qubits generated by Clifford gates | relative | “at most 5 CNOT gates” for the restricted four-qubit census. |
| C28 | arxiv | arXiv:2210.17034. 19388160 five-qubit Clifford vectors in 93 orbits, 293760 real Clifford vectors. | Five-qubit states generated by Clifford gates | relative | “we study the set of all 5-qubit Clifford states” — finite higher-dimensional case. |
| C29 | core | arXiv:1203.0722. SO(4) uses at most two CNOTs and six Ry, SO(8) uses 16 CNOTs with Ry and Rz. | Decomposition of orthogonal matrix and synthesis of two-qubit and three-qubit orthogonal gates | relative | “at most 2 CNOT gates and 6 one-qubit Ry gates” for a two-qubit operator. No endpoint range or arbitrary three-qubit conversion theorem. |
| C30 | scholar | doi:10.3390/info17111148 | A Unified Benchmark for Exact Dense Quantum State Preparation | relative | “Real Synthesis confined to sign-bearing targets” in a preparation benchmark. |
| C31 | arxiv | arXiv:1402.2219 | The rebit three-tangle and its relation to two-qubit entanglement | relative | “the rebit three-tangle can be negative” concerns entanglement invariants. |
| C32 | arxiv | arXiv:quant-ph/0001116 | On local invariants of pure three-qubit states | relative | “under local unitary transformations” — larger local group. |
| C33 | arxiv | arXiv:1707.03934 | On Local Unitary Equivalence of Two and Three-qubit States | relative | “local unitary equivalence for two and three-qubit mixed states” — different orbit criterion. |
| C34 | arxiv | arXiv:1102.4222 | Geometric local invariants and pure three-qubit states | relative | “local SU (2) and SL(2, C) invariants” — no SO(2) separation result identified. |
| C35 | arxiv | arXiv:quant-ph/0702046 | LU transformation invariant operators and LU transformation invariant | relative | “LU transformation invariant and SLOCC invariant” for larger groups. |
| C36 | oeis | A401691 | Number of stabilizer states on n qutrits | irrelevant | “n qutrits” — finite counting with local dimension three. |

## Unavailable

## Not searched

- Unindexed seminar notes, private branches, and full paywalled book chapters were outside coverage. Cambridge contents and citation context were checked. The lefttosolve2 recursive tree was truncated, so targeted PR searches supplemented the path screen. No unrestricted full-code index was available.

## Restatements

A (transformation groups). On the real unit sphere S^7 in (R²)⊗3 let K=SO(2)^3 act factorwise and D_ij be the orthogonal involution negating exactly the coordinates whose bits at i and j are both one. For each ordered labeling ABC, the union of K D_BC K D_BC K D_AB K and its inverse acting on any unit tensor covers the sphere, including both signs. Investigate double cosets and exact bounded generation on this homogeneous space, without enlarging K. Some source-target pairs need three factors even allowing every pair.

B (graph theory). Vertices are K-orbits of signed real unit 2×2×2 tensors as above. Join two vertices in color ij when representatives differ by D_ij, retaining loops. For every labeled path A-B-C the two-color graph has diameter three, still three with AC. The itinerary AB BC BC suffices for each ordered pair with endpoint marginal eigenvalue gap nonincreasing at A, its reverse for nondecreasing gaps, and BC BC for equal gaps. Search for orbit graph diameter and colored reachability results. No quotient by permutations or reflections.

- A via Scholar, query `"three qubits" orthogonal group double cosets real state synthesis SO(2) controlled Z`. Ten results. The benchmark synthesizes targets and the phase estimation paper counts rotations. No double-coset covering result identified.
- B via CORE, query `three qubit orbit graph diameter local gates entanglement CNOT distance`. Ten results. Žnidarič et al. give four on a line via GHZ with unrestricted local unitaries. Wei and Di synthesize operators. The same-author arXiv screen additionally found the finite orbit result C5.

## Statement comparison

- C1 and C2 are versions of one preparation result. Theorems 4–5 and Corollary 6 already refute the original obstruction, characterize preparation in at most two by a vanishing pair correlation, and give three for W even without connectivity restrictions. Thus the lower bound at the central pair is known. Section 8 reports generic ranks 4, 6, 7, 7, 7 respectively for AAA, AAB, ABA, ABB, ABC with letters here denoting distinct edges. The alternating pattern is proved universal. Generic rank seven does not establish global coverage for ABB or ABC. The all-source upper bound, exact neighborhoods, and full 18-word classification do not follow from the reported preparation theorem.
- C3 still poses the conjecture in the published abstract. The v1 comment only gives the page count. C4 raises an arbitrary-pair question in the general local model. C5 §3 reports line and unrestricted diameter three for the real Clifford restriction (480 vectors, six orbits). The last paragraph uses QC where the surrounding real discussion indicates QRC. This finite gate set allows reflections. C6 discussion on p.4 gives four on a line via GHZ, with no three-gate optimality claim for arbitrary pairs.
- The two-qubit one-CZ result and SO(4) synthesis overlap with ingredients of the shorter tests. A two-qubit operator budget alone supplies neither the exact range after AB nor the one-CZ frame criterion. Unitary orbit invariants need not separate rotation orbits. No match found for the signed invariant test, distinct-pair reduction, or exact word inequality.
- C16 Table III also gives 2, 2, 3, 4 adjacent CNOTs for R1–R4 preparation with phase gates. C28 reports real Clifford preparation costs 1, 3, 5, 7 for n=2 through 5. C11–C15 exhaust the five named targets in the brief, which reports nine raw hits without supplying further identifiers.

## Supplementary web and repository searches

- Web queries `"real three-qubit" "CZ" conversion Bruneton arbitrary states Perdomo`, `site:arxiv.org Perdomo Castaneda Vogeler real three qubit states conjecture 2026 preparation`, `"three-qubit states" "any other" CNOT distance optimal transformation 3 arbitrary initial states`, and `"three rebits" local invariants SO(2) entanglement orbit classification` led to the note, source, general-unitary paper and rebit invariants. The mixed-state title search led to 2402.04212. Cambridge chapter headings checked at https://assets.cambridge.org/97811070/02173/toc/9781107002173_toc.pdf.
- Web `site:zenodo.org "three-qubit" "Perdomo" CZ real preparation conversion` and `site:zenodo.org "three-qubit states" "CZ" preparation rotations` returned no results. DataCite descriptions checked for all three walk deposits. A401691 surfaced only as an unrelated OEIS result.
- Web `site:github.com Lean "2201.03724" OR "real three-qubit states" controlled Z` yielded no match. GitHub issue search with is:pr on 2201.03724, 2201.03724v1, S0219749924500461, 2012.14031, 2603.00845, 2601.16474, 2402.04212, 2510.18208 separately returned zero each. Searches include open PRs. Additional filters included `is:open Perdomo "qubit"`, `is:open "three-qubit" preparation Lean`, `"real three-qubit" CZ`, and scoped searches for qubit, controlled-Z and three-qubit preparation in lefttosolve2/open-math-agents and google-deepmind/formal-conjectures. No matching conversion proof. The jpbruneton/open_quantum_problems PRs 5 and 10 concern publication and ordering of the same preparation note. Trees checked for the two Lean repositories, the note repository and kolinhuang0427/open-math-results.
