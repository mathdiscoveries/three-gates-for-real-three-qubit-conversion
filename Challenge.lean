/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Real three-qubit circuits

The basis index is (b₂,b₁,b₀). An edge is named by the qubit it omits.
A line lists the labels in positions 2,1,0 as A,B,C. This only specifies
which qubits a formula addresses. The circuit has no relabeling operation.
-/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion

open Matrix
open scoped Kronecker

noncomputable section

/-- A computational basis index, most significant bit first. -/
abbrev Bits := Fin 2 × Fin 2 × Fin 2

/-- Real amplitudes on the eight basis vectors. -/
abbrev Tensor3 := Bits → ℝ

/-- The signed sphere, with its ordinary vector equality. -/
abbrev RealUnit3 := {x : Tensor3 // ∑ b, x b ^ 2 = 1}

/-- Edge e joins the two labels other than e. -/
abbrev Edge3 := Fin 3

/-- The six ordered labelings, with l 2 = A, l 1 = B and l 0 = C. -/
abbrev Line3 := Equiv.Perm (Fin 3)

/-- The edges AB and BC in that order. -/
def Line3.edges (l : Line3) : List Edge3 := [l 0, l 2]

/-- Read a bit by its label, numbered from the right. -/
def bitAt (b : Bits) (i : Fin 3) : Fin 2 := ![b.2.2, b.2.1, b.1] i

/-- Controlled Z negates exactly those entries with both incident bits set. -/
def cz (e : Edge3) (x : Tensor3) : Tensor3 := fun b =>
  if bitAt b (e + 1) = 1 ∧ bitAt b (e + 2) = 1 then -x b else x b

/-- A two-component column. -/
abbrev Vec2 := Fin 2 → ℝ

/-- A real one-qubit matrix. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- A real two-qubit matrix with rows and columns in binary order. -/
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

/-- The rotation Ry(2t). -/
def rot (t : ℝ) : Mat2 := !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- Act on a single factor by a real matrix, keeping both other bits fixed. -/
def onBit (i : Fin 3) (U : Mat2) (x : Tensor3) : Tensor3 := fun b =>
  ∑ j : Fin 2, U (bitAt b i) j *
    x (if i = 2 then j else b.1, if i = 1 then j else b.2.1, if i = 0 then j else b.2.2)

/-- Independent local rotations with angles indexed by the three labels. -/
def layer (t : Fin 3 → ℝ) (x : Tensor3) : Tensor3 :=
  onBit 2 (rot (t 2)) (onBit 1 (rot (t 1)) (onBit 0 (rot (t 0)) x))

/-- Use exactly the listed CZs in time order, with a free rotation layer before
each gate and one more at the end. The last equality compares all signed entries. -/
def ryConverts (w : List Edge3) (x y : Tensor3) : Prop :=
  w.foldr (fun e (next : Tensor3 → Prop) z => ∃ t, next (cz e (layer t z)))
    (fun z => ∃ t, layer t z = y) x

/-- The source basis vector at index 000. -/
def ket000Real : Tensor3 := fun b => if b = (0, 0, 0) then 1 else 0

/-- The normalized positive superposition of the three single excitations. -/
def wStateReal : Tensor3 := fun b =>
  if b = (0, 0, 1) ∨ b = (0, 1, 0) ∨ b = (1, 0, 0) then 1 / Real.sqrt 3 else 0

/-- Euclidean distance in amplitude space. -/
def separation (x y : Tensor3) : ℝ := Real.sqrt (∑ b, (x b - y b) ^ 2)

/-- The normalized vector (1,2,3,4,5,6,7,8) in increasing binary order. -/
def sampleX : Tensor3 := fun b =>
  (1 + 4 * (b.1.val : ℝ) + 2 * (b.2.1.val : ℝ) + (b.2.2.val : ℝ)) / Real.sqrt 204

/-- The normalized vector (1,2,3,−4,5,6,−7,8) after CZs on 21 and 10. -/
def sampleY : Tensor3 := cz 2 (cz 0 sampleX)

/-- Minimum cost n over all edge words, including attainment. -/
def costIs (x y : Tensor3) (n : ℕ) : Prop :=
  (∃ w : List Edge3, w.length = n ∧ ryConverts w x y) ∧
  ∀ w : List Edge3, ryConverts w x y → n ≤ w.length

/-- Columns indexed by A and rows by BC, respecting the supplied order. -/
def slices (l : Line3) (x : Tensor3) : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun bc a =>
    let b := (![bc.2, bc.1, a] : Fin 3 → Fin 2) ∘ l.symm
    x (b 2, b 1, b 0)

/-- Eigenvalue gap of the trace-one Gram matrix on A for a unit tensor. -/
def radius (l : Line3) (x : Tensor3) : ℝ :=
  Real.sqrt (1 - 4 * ((slices l x)ᵀ * slices l x).det)

/-- Real quarter turn. -/
def J : Mat2 := !![0, -1; 1, 0]

/-- The ordered pair Z,X. -/
def spin (i : Fin 2) : Mat2 := if i = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]

/-- Expectations of Z and X on A. -/
def marginal (l : Line3) (x : Tensor3) : Vec2 :=
  fun i => x ⬝ᵥ onBit (l 2) (spin i) x

/-- Joint Z,X expectation matrix on AB, with A indexing rows. -/
def joint (l : Line3) (x : Tensor3) : Mat2 :=
  Matrix.of fun i j => x ⬝ᵥ onBit (l 2) (spin i) (onBit (l 1) (spin j) x)

/-- The symmetric matrix for the maximum squared radius after rotations and one AB gate on a unit input. -/
def spectralMatrix (l : Line3) (x : Tensor3) : Mat2 :=
  vecMulVec (marginal l x) (marginal l x) + Jᵀ * joint l x * (joint l x)ᵀ * J

/-- Larger eigenvalue by the symmetric two-by-two formula. -/
def spectralLimit (l : Line3) (x : Tensor3) : ℝ :=
  let L := spectralMatrix l x
  (L 0 0 + L 1 1 + Real.sqrt ((L 0 0 - L 1 1) ^ 2 + 4 * L 0 1 ^ 2)) / 2

/-- Signed YY expectation on the two labels incident to e, using Y = iJ. -/
def yy (e : Edge3) (x : Tensor3) : ℝ := -(x ⬝ᵥ onBit (e+1) J (onBit (e+2) J x))

/-- Unnormalized complex Y coordinate for the signs s₂,s₁,s₀. -/
def phaseCoord (x : Tensor3) (s₂ s₁ s₀ : ℝ) : ℂ :=
  ∑ b, (x b : ℂ) * (-Complex.I * s₂) ^ b.1.val *
    (-Complex.I * s₁) ^ b.2.1.val * (-Complex.I * s₀) ^ b.2.2.val

/-- Product over the four sign triples with positive product. -/
def phaseProduct (x : Tensor3) : ℂ :=
  phaseCoord x 1 1 1 * phaseCoord x 1 (-1) (-1) *
    phaseCoord x (-1) 1 (-1) * phaseCoord x (-1) (-1) 1

/-- The local orbit test, retaining the complex phase and all three signs. -/
def zeroTest (x y : Tensor3) : Prop :=
  (∀ e, yy e x = yy e y) ∧ phaseProduct x = phaseProduct y

/-- A positively oriented orthonormal frame. -/
def oriented (H : Mat4) : Prop := Hᵀ * H = 1 ∧ H.det = 1

/-- The ordered column factorization M V = H[:,0:2] L with V a rotation.
The two diagonal entries of L are in decreasing order, allowing equality. -/
def frame (l : Line3) (x : Tensor3) (H : Mat4) : Prop :=
  oriented H ∧ ∃ t : ℝ, ∀ i j, (slices l x * rot t) i j =
    H i (0, j) * Real.sqrt ((1 + (if j = 0 then radius l x else -radius l x)) / 2)

/-- In frame coordinates act by R(u) and R(v)Z on the two successive planes. -/
def transfer (H G : Mat4) (u v : ℝ) : Mat4 :=
  G * (Matrix.of fun i j : Fin 2 × Fin 2 =>
    if i.1 = j.1 then
      if i.1 = 0 then rot u i.2 j.2 else (rot v * spin 0) i.2 j.2
    else 0) * Hᵀ

/-- The ordered traces against Q and P, with P = J ⊗ I and Q = I ⊗ J. -/
def traces (H G : Mat4) (u v : ℝ) : ℝ × ℝ :=
  let O := transfer H G u v
  let P := J ⊗ₖ (1 : Mat2)
  let Q := (1 : Mat2) ⊗ₖ J
  ((Qᵀ * O * P * Oᵀ).trace, (Pᵀ * O * Q * Oᵀ).trace)

/-- Joint solvability for the two traces. Only at zero radius is u free. -/
def traceTest (r : ℝ) (H G : Mat4) : Prop :=
  ∃ u v : ℝ, (r = 0 ∨ u = 0) ∧ traces H G u v = (0, 0)

/-- The BC test, separating rank one from the two-column case. -/
def oneTest (l : Line3) (x y : Tensor3) : Prop :=
  radius l x = radius l y ∧
    (radius l x = 1 ∨ (radius l x < 1 ∧
      ∃ H G, frame l x H ∧ frame l y G ∧ traceTest (radius l x) H G))

/-- The two unit directions and the radius constraint after the AB gate. -/
def admissible (l : Line3) (x y : Tensor3) (n m : Vec2) : Prop :=
  n ⬝ᵥ n = 1 ∧ m ⬝ᵥ m = 1 ∧
    (marginal l x ⬝ᵥ n) ^ 2 + ((J *ᵥ n) ⬝ᵥ (joint l x *ᵥ m)) ^ 2 = radius l y ^ 2

/-- Direction of Z conjugated by a rotation of angle t. -/
def axis (t : ℝ) : Vec2 := ![Real.cos (2*t), -Real.sin (2*t)]

/-- Test AB then BC using the rotated input, with no initial action on C. -/
def distinctTest (l : Line3) (x y : Tensor3) : Prop :=
  ∃ s t : ℝ, admissible l x y (axis s) (axis t) ∧
    oneTest l (cz (l 0) (onBit (l 2) (rot s) (onBit (l 1) (rot t) x))) y

/-- Accept a count if a corresponding test passes on some ordered labeling. -/
def accepts (x y : Tensor3) (n : ℕ) : Prop :=
  (n = 0 ∧ zeroTest x y) ∨ (n = 1 ∧ ∃ l, oneTest l x y) ∨
  (n = 2 ∧ ∃ l, radius l x = radius l y ∨ distinctTest l x y)

/-- Three edges in chronological order, including repetitions. -/
abbrev Triple := Edge3 × Edge3 × Edge3

/-- Rational polynomials in the sixteen amplitudes and one scalar.
The extra variable is none and a true flag selects the target. -/
abbrev TestPoly := MvPolynomial (Option (Bool × Bits)) ℚ

/-- A finite disjunction of finite lists of polynomial tests.
A true flag requests strict negativity and false allows equality too. -/
abbrev Branches := List (List (TestPoly × Bool))

/-- Insert the endpoint amplitudes, retaining the scalar indeterminate. -/
def specializeAt (x y : Tensor3) (p : TestPoly) : Polynomial ℝ :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℚ ℝ))
    (fun o => Option.elim o Polynomial.X (fun k =>
      Polynomial.C (if k.1 then y k.2 else x k.2))) p

/-- Evaluate a finite list of alternatives at the given scalar. -/
def passes (B : Branches) (x y : Tensor3) (t : ℝ) : Prop :=
  ∃ branch ∈ B, ∀ a ∈ branch,
    let z := (specializeAt x y a.1).eval t
    if a.2 then z < 0 else z ≤ 0

/-- Hit each real root of each nonzero specialized polynomial and each
complementary interval, by matching both strict comparisons to every root. -/
def samples (B : Branches) (x y : Tensor3) (S : Finset ℝ) : Prop :=
  ∀ t : ℝ, ∃ s ∈ S, ∀ branch ∈ B, ∀ a ∈ branch, ∀ r : ℝ,
    specializeAt x y a.1 ≠ 0 → (specializeAt x y a.1).eval r = 0 →
    (t < r ↔ s < r) ∧ (r < t ↔ r < s)

/-! ## Conversion and sharpness -/

/-- Every ordered pair of signed unit tensors admits a circuit on every
specified line with at most three CZs. Even with all edges, no word of length
at most two takes the source basis vector to W. -/
theorem real_line_conversion :
    (∀ l : Line3, ∀ x y : RealUnit3, ∃ w : List Edge3, w.length ≤ 3 ∧
      (∀ e ∈ w, e ∈ l.edges) ∧ ryConverts w x y) ∧
    (∀ w : List Edge3, w.length ≤ 2 → ¬ ryConverts w ket000Real wStateReal) := by
  sorry

/-- Forward and reverse three-slot constructions for weakly ordered radii,
including the two-slot construction at equality. -/
theorem ordered_conversion (l : Line3) (x y : RealUnit3) :
    (radius l y ≤ radius l x → ryConverts [l 0, l 2, l 2] x y) ∧
    (radius l x ≤ radius l y → ryConverts [l 2, l 2, l 0] x y) ∧
    (radius l x = radius l y → ryConverts [l 2, l 2] x y) := by
  sorry

/-- Exact spectral thresholds in both orders, without any initial radius ordering. -/
theorem spectral_criteria (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 0, l 2, l 2] x y ↔ radius l y ^ 2 ≤ spectralLimit l x) ∧
    (ryConverts [l 2, l 2, l 0] x y ↔ radius l x ^ 2 ≤ spectralLimit l y) := by
  sorry

/-- The open region of unrestricted cost three around the normalized pair 000,W. -/
theorem distance_three_region :
    (∑ b, ket000Real b ^ 2) = 1 ∧ (∑ b, wStateReal b ^ 2) = 1 ∧
    ∀ x y : RealUnit3, separation x ket000Real + separation y wStateReal < 1 / 3 →
      costIs x y 3 := by
  sorry

/-- An open neighborhood of the displayed normalized pair has unrestricted cost two. -/
theorem distance_two_region :
    (∑ b, sampleX b ^ 2) = 1 ∧ (∑ b, sampleY b ^ 2) = 1 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : RealUnit3, separation x sampleX + separation y sampleY < ε →
      costIs x y 2 := by
  sorry

/-! ## Shorter words -/

/-- Local equivalence is classified by the three signed YY values and the complex product. -/
theorem zero_criterion (x y : RealUnit3) :
    ryConverts [] x y ↔ zeroTest x y := by
  sorry

/-- The one-BC criterion, with existence and independence of frames below radius one. -/
theorem one_criterion (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 2] x y ↔ oneTest l x y) ∧
    (radius l x = radius l y → radius l x < 1 →
      (∃ H G, frame l x H ∧ frame l y G) ∧
      ∀ H G, frame l x H → frame l y G →
        (ryConverts [l 2] x y ↔ traceTest (radius l x) H G)) := by
  sorry

/-- For oriented frames the first trace is affine in the circle coordinates at
v+u and the second is affine in the circle coordinates at v−u. -/
theorem affine_traces (H G : Mat4) (hH : oriented H) (hG : oriented G) :
    ∃ a b c d e f : ℝ, ∀ u v : ℝ,
      traces H G u v = (a + b * Real.cos (v + u) + c * Real.sin (v + u),
        d + e * Real.cos (v - u) + f * Real.sin (v - u)) := by
  sorry

/-- Exact repeated-edge and distinct-edge tests, in the given order. -/
theorem two_criteria (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 2, l 2] x y ↔ radius l x = radius l y) ∧
    (ryConverts [l 0, l 2] x y ↔ distinctTest l x y) := by
  sorry

/-- Each of the four tests admits a uniform finite list of algebraic branches.
The first three are evaluated at the scalar zero. The distinct-edge test
is stated for endpoints that no repeated edge converts, and there it holds
exactly when its branches accept some real scalar. -/
theorem scalar_reduction (l : Line3) :
    ∃ B₀ B₁ B₂ B₃ : Branches, ∀ x y : RealUnit3,
      (zeroTest x y ↔ passes B₀ x y 0) ∧
      (oneTest l x y ↔ passes B₁ x y 0) ∧
      (radius l x = radius l y ↔ passes B₂ x y 0) ∧
      ((∀ k : Line3, radius k x ≠ radius k y) →
        (distinctTest l x y ↔ ∃ t : ℝ, passes B₃ x y t)) := by
  sorry

/-- With algebraic amplitudes the specialized coefficients are algebraic.
A finite algebraic sample exists, and any sample covering the roots and gaps
suffices to decide the existential sign test. -/
theorem finite_root_test (B : Branches) (x y : RealUnit3)
    (hx : ∀ b, IsAlgebraic ℚ (x.val b)) (hy : ∀ b, IsAlgebraic ℚ (y.val b)) :
    (∀ branch ∈ B, ∀ a ∈ branch, ∀ n : ℕ,
      IsAlgebraic ℚ ((specializeAt x y a.1).coeff n)) ∧
    (∃ S : Finset ℝ, samples B x y S ∧ ∀ s ∈ S, IsAlgebraic ℚ s) ∧
    ∀ S : Finset ℝ, samples B x y S →
      ((∃ t, passes B x y t) ↔ ∃ t ∈ S, passes B x y t) := by
  sorry

/-- The unrestricted cost is the first accepted count below three, or three
when all shorter counts fail. -/
theorem first_success (x y : RealUnit3) (n : ℕ) :
    costIs x y n ↔ n ≤ 3 ∧ (n = 3 ∨ accepts x y n) ∧
      ∀ k : ℕ, k < n → ¬ accepts x y k := by
  sorry

/-! ## Preparation -/

/-- The first two edges must differ and this suffices for every last edge.
Of the 27 ordered triples, 18 work universally, including all six triangles. -/
theorem preparation_words :
    let U : Set Triple := {p | ∀ y : RealUnit3,
      ryConverts [p.1, p.2.1, p.2.2] ket000Real y}
    let triangles : Set Triple := {p | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
    (∀ p : Triple, p ∈ U ↔ p.1 ≠ p.2.1) ∧ Fintype.card Triple = 27 ∧
      U.ncard = 18 ∧ triangles ⊆ U ∧ triangles.ncard = 6 := by
  sorry

end

end ThreeGatesForRealThreeQubitConversion
