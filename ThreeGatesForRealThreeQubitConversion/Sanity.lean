/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Main
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Concrete tests for signed real three-qubit circuits

Witnesses use the line 2–1–0, the source 000 and the normalized W state.
Tests of the underlying linear maps also use unnormalized tensors.
-/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion.Sanity

open Matrix
open scoped Kronecker

noncomputable section

theorem ket_norm : ∑ b, ket000Real b ^ 2 = 1 := by
  norm_num [ket000Real, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem w_norm : ∑ b, wStateReal b ^ 2 = 1 := by
  norm_num [wStateReal, Fintype.sum_prod_type, Fin.sum_univ_two, div_pow, Real.sq_sqrt]

theorem sample_norm : ∑ b, sampleX b ^ 2 = 1 := by
  norm_num [sampleX, Fintype.sum_prod_type, Fin.sum_univ_two, div_pow, Real.sq_sqrt]

theorem sample_target_norm : ∑ b, sampleY b ^ 2 = 1 := by
  norm_num [sampleY, cz, bitAt, sampleX, Fintype.sum_prod_type, Fin.sum_univ_two,
    div_pow, Real.sq_sqrt]

theorem oriented_one : oriented 1 := by simp [oriented]

theorem ket_algebraic (b : Bits) : IsAlgebraic ℚ (ket000Real b) := by
  unfold ket000Real
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-! ## Domains of the statements -/

theorem ordered_conversion_nonvacuous :
    ∃ (_ : Line3) (_ _ : RealUnit3), True :=
  ⟨Equiv.refl _, ⟨ket000Real, ket_norm⟩, ⟨wStateReal, w_norm⟩, trivial⟩

theorem spectral_criteria_nonvacuous :
    ∃ (_ : Line3) (_ _ : RealUnit3), True := ordered_conversion_nonvacuous

theorem one_criterion_nonvacuous :
    ∃ (_ : Line3) (_ _ : RealUnit3), True := ordered_conversion_nonvacuous

theorem two_criteria_nonvacuous :
    ∃ (_ : Line3) (_ _ : RealUnit3), True := ordered_conversion_nonvacuous

theorem zero_criterion_nonvacuous : ∃ (_ _ : RealUnit3), True :=
  ⟨⟨ket000Real, ket_norm⟩, ⟨wStateReal, w_norm⟩, trivial⟩

theorem first_success_nonvacuous : ∃ (_ _ : RealUnit3) (_ : ℕ), True :=
  ⟨⟨ket000Real, ket_norm⟩, ⟨wStateReal, w_norm⟩, 3, trivial⟩

theorem scalar_reduction_nonvacuous : ∃ _ : Line3, True := ⟨Equiv.refl _, trivial⟩

theorem affine_traces_nonvacuous :
    ∃ H G : Mat4, ∃ _ : oriented H, ∃ _ : oriented G, True :=
  ⟨1, 1, oriented_one, oriented_one, trivial⟩

theorem finite_root_test_nonvacuous :
    ∃ (_ : Branches) (x y : RealUnit3), ∃ _ : ∀ b, IsAlgebraic ℚ (x.val b),
      ∃ _ : ∀ b, IsAlgebraic ℚ (y.val b), True :=
  ⟨[[(0, false)]], ⟨ket000Real, ket_norm⟩, ⟨ket000Real, ket_norm⟩,
    ket_algebraic, ket_algebraic, trivial⟩

theorem real_line_conversion_short_word : ∃ w : List Edge3, w.length ≤ 2 :=
  ⟨[0, 2], le_rfl⟩

theorem distance_three_region_nonvacuous :
    ∃ x y : RealUnit3, separation x ket000Real + separation y wStateReal < 1 / 3 := by
  refine ⟨⟨ket000Real, ket_norm⟩, ⟨wStateReal, w_norm⟩, ?_⟩
  norm_num [separation]

theorem distance_two_region_nonvacuous (ε : ℝ) (h : 0 < ε) :
    ∃ x y : RealUnit3, separation x sampleX + separation y sampleY < ε := by
  refine ⟨⟨sampleX, sample_norm⟩, ⟨sampleY, sample_target_norm⟩, ?_⟩
  simpa [separation] using h

/-! ## Types, indexing and gates -/

theorem bits_yes : Fintype.card Bits = 8 := by simp [Bits]
theorem bits_no : Fintype.card Bits ≠ 7 := by rw [bits_yes]; decide
theorem tensor_yes : Nonempty Tensor3 := ⟨ket000Real⟩
theorem tensor_no : (0 : Tensor3) ≠ 1 := zero_ne_one
theorem unit_yes : Nonempty RealUnit3 := ⟨⟨ket000Real, ket_norm⟩⟩
theorem unit_no : ¬ ∃ x : RealUnit3, x.val = 0 := by
  rintro ⟨x, h⟩
  have hx := x.property
  rw [h] at hx
  simp at hx
theorem edge_yes : Fintype.card Edge3 = 3 := rfl
theorem edge_no : Fintype.card Edge3 ≠ 4 := by decide
theorem line_yes : Nonempty Line3 := ⟨Equiv.refl _⟩
theorem line_no : ¬ ∃ l : Line3, l 2 = l 0 := by
  rintro ⟨l, h⟩
  exact (by decide : (2 : Fin 3) ≠ 0) (l.injective h)
theorem vec_yes : Nonempty Vec2 := ⟨0⟩
theorem vec_no : (0 : Vec2) ≠ 1 := zero_ne_one
theorem mat2_yes : Nonempty Mat2 := ⟨1⟩
theorem mat2_no : (1 : Mat2) ≠ 0 := one_ne_zero
theorem mat4_yes : Nonempty Mat4 := ⟨1⟩
theorem mat4_no : (1 : Mat4) ≠ 0 := one_ne_zero
theorem triple_yes : Fintype.card Triple = 27 := by simp [Triple, Edge3]
theorem triple_no : Fintype.card Triple ≠ 18 := by rw [triple_yes]; decide
theorem poly_yes : Nonempty TestPoly := ⟨0⟩
theorem poly_no : (0 : TestPoly) ≠ 1 := zero_ne_one
theorem branches_yes : Nonempty Branches := ⟨[[]]⟩
theorem branches_no : ([] : Branches) ≠ [[]] := by intro h; cases h

theorem edges_yes : Line3.edges (Equiv.refl _) = [0, 2] := rfl
theorem edges_no : (1 : Edge3) ∉ Line3.edges (Equiv.refl _) := by
  rw [edges_yes]
  decide
theorem bit_yes : bitAt (1, 0, 0) 2 = 1 := rfl
theorem bit_no : bitAt (1, 0, 0) 0 ≠ 1 := by decide
theorem ket_yes : ket000Real (0, 0, 0) = 1 := rfl
theorem ket_no : ket000Real (0, 0, 1) ≠ 1 := zero_ne_one
theorem w_yes : wStateReal (0, 0, 1) = 1 / Real.sqrt 3 := rfl
theorem w_no : wStateReal (0, 0, 0) ≠ 1 := zero_ne_one
theorem cz_yes : cz 0 1 (1, 1, 0) = -1 := rfl
theorem cz_no : cz 0 1 (1, 0, 1) ≠ -1 := by change (1 : ℝ) ≠ -1; norm_num
theorem sample_x_yes : sampleX (0, 0, 0) = 1 / Real.sqrt 204 := by norm_num [sampleX]
theorem sample_x_no : sampleX (0, 0, 0) ≠ 0 := by rw [sample_x_yes]; positivity
theorem sample_y_yes : sampleY (0, 1, 1) = -(4 / Real.sqrt 204) := by
  change -sampleX (0, 1, 1) = _
  norm_num [sampleX]
theorem sample_y_no : sampleY (0, 1, 1) ≠ 0 := by
  rw [sample_y_yes, neg_ne_zero]
  positivity
theorem separation_yes : separation ket000Real 0 = 1 := by
  simp [separation, ket_norm]
theorem separation_no : separation ket000Real 0 ≠ 0 := by rw [separation_yes]; exact one_ne_zero

theorem rot_yes : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]
theorem rot_no : rot 0 ≠ 0 := by rw [rot_yes]; exact one_ne_zero

theorem onBit_yes (i : Fin 3) (x : Tensor3) : onBit i 1 x = x := by
  funext b
  simp only [onBit, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  fin_cases i <;> simp [bitAt]

theorem onBit_no : onBit 0 1 ket000Real ≠ 0 := by
  rw [onBit_yes]
  exact fun h => one_ne_zero (α := ℝ) (congrFun h (0, 0, 0))

theorem layer_yes (x : Tensor3) : layer 0 x = x := by simp [layer]
theorem layer_no : layer 0 ket000Real ≠ 0 := by
  rw [layer_yes, ← onBit_yes 0 ket000Real]
  exact onBit_no

theorem converts_yes : ryConverts [0, 2] sampleX sampleY := by
  refine ⟨0, 0, 0, ?_⟩
  simp [sampleY]

theorem converts_no : ¬ ryConverts [] ket000Real wStateReal := by
  rintro ⟨t, ht⟩
  have h : layer t ket000Real (0, 0, 0) * layer t ket000Real (0, 1, 1) =
      layer t ket000Real (0, 0, 1) * layer t ket000Real (0, 1, 0) := by
    simp [layer, onBit, bitAt, ket000Real]
    ring
  rw [ht] at h
  norm_num [wStateReal] at h

theorem cost_yes : costIs ket000Real ket000Real 0 :=
  ⟨⟨[], rfl, 0, layer_yes _⟩, fun _ _ => Nat.zero_le _⟩

theorem cost_no : ¬ costIs ket000Real ket000Real 1 :=
  fun h => Nat.not_succ_le_zero 0 (h.2 [] ⟨0, layer_yes _⟩)

/-! ## Marginals, spectral threshold and local invariants -/

theorem slices_yes : slices (Equiv.refl _) ket000Real (0, 0) 0 = 1 := rfl
theorem slices_no : slices (Equiv.refl _) ket000Real (1, 0) 0 ≠ 1 := zero_ne_one

theorem radius_yes : radius (Equiv.refl _) ket000Real = 1 := by
  norm_num [radius, det_fin_two, mul_apply, Fintype.sum_prod_type, slices, ket000Real]

theorem radius_no : radius (Equiv.refl _) ket000Real ≠ 0 := by
  rw [radius_yes]
  exact one_ne_zero

theorem j_yes : J 0 1 = -1 := rfl
theorem j_no : J 0 1 ≠ 1 := by rw [j_yes]; norm_num
theorem spin_yes : spin 0 1 1 = -1 := rfl
theorem spin_no : spin 1 1 1 ≠ -1 := by change (0 : ℝ) ≠ -1; norm_num

theorem marginal_yes : marginal (Equiv.refl _) ket000Real = ![1, 0] := by
  ext i
  fin_cases i <;> norm_num [marginal, dotProduct, Fintype.sum_prod_type, ket000Real,
    onBit, bitAt, spin]

theorem marginal_no : marginal (Equiv.refl _) ket000Real ≠ 0 := by
  rw [marginal_yes]
  exact fun h => one_ne_zero (α := ℝ) (congrFun h 0)

theorem joint_yes : joint (Equiv.refl _) ket000Real 0 0 = 1 := by
  norm_num [joint, dotProduct, Fintype.sum_prod_type, ket000Real, onBit, bitAt, spin]

theorem joint_no : joint (Equiv.refl _) ket000Real 0 0 ≠ 0 := by
  rw [joint_yes]
  exact one_ne_zero

theorem spectralMatrix_yes (l : Line3) : spectralMatrix l 0 = 0 := by
  have ha : marginal l 0 = 0 := by ext; simp [marginal]
  have hT : joint l 0 = 0 := by ext; simp [joint]
  simp [spectralMatrix, ha, hT]

theorem spectralMatrix_no : spectralMatrix (Equiv.refl _) 0 ≠ 1 := by
  rw [spectralMatrix_yes]
  exact zero_ne_one

theorem limit_yes : spectralLimit (Equiv.refl _) 0 = 0 := by
  simp [spectralLimit, spectralMatrix_yes]
theorem limit_no : spectralLimit (Equiv.refl _) 0 ≠ 1 := by
  rw [limit_yes]
  exact zero_ne_one

theorem yy_yes : yy 0 ket000Real = 0 := by
  norm_num [yy, dotProduct, Fintype.sum_prod_type, ket000Real, onBit, bitAt, J]

theorem yy_no : yy 0 wStateReal ≠ 0 := by
  have h : yy 0 wStateReal = 2/3 := by
    norm_num [yy, dotProduct, Fintype.sum_prod_type, wStateReal, onBit, bitAt, J]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h]
  norm_num

theorem coord_yes (a b c : ℝ) : phaseCoord ket000Real a b c = 1 := by
  simp [phaseCoord, Fintype.sum_prod_type, ket000Real]
theorem coord_no : phaseCoord ket000Real 1 1 1 ≠ 0 := by rw [coord_yes]; exact one_ne_zero
theorem product_yes : phaseProduct ket000Real = 1 := by simp [phaseProduct, coord_yes]
theorem product_no : phaseProduct ket000Real ≠ 0 := by rw [product_yes]; exact one_ne_zero
theorem zero_yes : zeroTest ket000Real ket000Real := ⟨fun _ => rfl, rfl⟩
theorem zero_no : ¬ zeroTest ket000Real wStateReal :=
  fun h => yy_no ((h.1 0).symm.trans yy_yes)

/-! ## Frames and the one-edge equations -/

theorem oriented_no : ¬ oriented 0 := by simp [oriented]
theorem frame_yes : frame (Equiv.refl _) ket000Real 1 := by
  refine ⟨oriented_one, 0, ?_⟩
  simp only [rot_yes, Matrix.mul_one, radius_yes]
  rintro ⟨b,c⟩ j
  fin_cases b <;> fin_cases c <;> fin_cases j <;>
    norm_num [slices, ket000Real, Matrix.one_apply]

theorem frame_no : ¬ frame (Equiv.refl _) ket000Real 0 := fun h => oriented_no h.1

theorem transfer_yes : transfer 1 1 0 0 (1,1) (1,1) = -1 := by
  simp [transfer, spin]
theorem transfer_no : transfer 1 1 0 0 (1,1) (1,1) ≠ 1 := by rw [transfer_yes]; norm_num

theorem traces_yes : traces 1 1 0 0 = (0, 0) := by
  norm_num [traces, transfer, rot_yes, J, spin, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

theorem trace_yes : traceTest 1 1 1 := ⟨0, 0, Or.inr rfl, traces_yes⟩

theorem one_yes : oneTest (Equiv.refl _) ket000Real ket000Real :=
  ⟨rfl, Or.inl radius_yes⟩

theorem w_radius : radius (Equiv.refl _) wStateReal = 1 / 3 := by
  norm_num [radius, det_fin_two, mul_apply, Fintype.sum_prod_type, slices, wStateReal,
    ← sq, inv_pow, Real.sq_sqrt]
  rw [show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  norm_num

theorem one_no : ¬ oneTest (Equiv.refl _) ket000Real wStateReal := by
  intro h
  have h' := h.1
  rw [radius_yes, w_radius] at h'
  norm_num at h'

theorem ordered_conversion_tie :
    ∃ (l : Line3) (x y : RealUnit3), radius l x = radius l y ∧
      radius l x ≤ radius l y ∧ radius l y ≤ radius l x :=
  ⟨Equiv.refl _, ⟨ket000Real, ket_norm⟩, ⟨ket000Real, ket_norm⟩, rfl, le_rfl, le_rfl⟩

theorem one_criterion_interior :
    ∃ (l : Line3) (x y : RealUnit3), radius l x = radius l y ∧ radius l x < 1 := by
  refine ⟨Equiv.refl _, ⟨wStateReal, w_norm⟩, ⟨wStateReal, w_norm⟩, rfl, ?_⟩
  change radius (Equiv.refl _) wStateReal < 1
  rw [w_radius]
  norm_num

/-- The distinct-edge search has inputs even after all repeated edges are excluded. -/
theorem scalar_reduction_mismatch :
    ∃ x y : RealUnit3, ∀ l : Line3, radius l x ≠ radius l y := by
  refine ⟨⟨ket000Real, ket_norm⟩, ⟨wStateReal, w_norm⟩, ?_⟩
  intro l
  have perm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ b : Bits,
      ket000Real (bitAt b i, bitAt b j, bitAt b k) = ket000Real b ∧
      wStateReal (bitAt b i, bitAt b j, bitAt b k) = wStateReal b := by
    have hs : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a b c : Fin 2,
        let t := (bitAt (a,b,c) i, bitAt (a,b,c) j, bitAt (a,b,c) k)
        (t = (0,0,0) ↔ (a,b,c) = (0,0,0)) ∧
        ((t = (0,0,1) ∨ t = (0,1,0) ∨ t = (1,0,0)) ↔
         ((a,b,c) = (0,0,1) ∨ (a,b,c) = (0,1,0) ∨ (a,b,c) = (1,0,0))) := by decide
    rintro i j k hij hik hjk ⟨a,b,c⟩
    obtain ⟨h₁, h₂⟩ := hs i j k hij hik hjk a b c
    simp only [ket000Real, wStateReal, h₁, h₂, and_self]
  have h := perm (l.symm 2) (l.symm 1) (l.symm 0)
    (l.symm.injective.ne (by decide)) (l.symm.injective.ne (by decide))
    (l.symm.injective.ne (by decide))
  have hk : slices l ket000Real = slices (Equiv.refl _) ket000Real := by
    ext bc a
    exact (h (a, bc)).1
  have hw : slices l wStateReal = slices (Equiv.refl _) wStateReal := by
    ext bc a
    exact (h (a, bc)).2
  change radius l ket000Real ≠ radius l wStateReal
  unfold radius
  rw [hk, hw]
  exact fun he => one_no ⟨he, Or.inl radius_yes⟩

/-- A rank-two input probes the occupied plane without using the complementary block. -/
theorem traces_no (v : ℝ) :
    traces (Matrix.of fun i j : Fin 2 × Fin 2 =>
      if i.2 = 0 ∧ j.1 = 0 ∧ i.1 = j.2 then 1 else 0) 1 0 v ≠ (0, 0) := by
  intro h
  have h' := congrArg Prod.fst h
  norm_num [traces, transfer, rot_yes, J, spin, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply] at h'

theorem trace_no : ¬ traceTest 1 (Matrix.of fun i j : Fin 2 × Fin 2 =>
    if i.2 = 0 ∧ j.1 = 0 ∧ i.1 = j.2 then 1 else 0) 1 := by
  rintro ⟨u, v, h | rfl, hv⟩
  · exact one_ne_zero h
  · exact traces_no v hv

/-! ## Short words and algebraic decision tests -/

theorem axis_yes : axis 0 = ![1, 0] := by simp [axis]
theorem axis_no : axis 0 0 ≠ 0 := by rw [axis_yes]; exact one_ne_zero

theorem admissible_yes :
    admissible (Equiv.refl _) ket000Real ket000Real (axis 0) (axis 0) := by
  have h : joint (Equiv.refl _) ket000Real 1 0 = 0 := by
    norm_num [joint, dotProduct, Fintype.sum_prod_type, ket000Real, onBit, bitAt, spin]
  norm_num [admissible, axis_yes, marginal_yes, radius_yes, J, mulVec, dotProduct, h]

theorem admissible_no : ¬ admissible (Equiv.refl _) ket000Real ket000Real 0 0 := by
  simp [admissible]

theorem distinct_yes : distinctTest (Equiv.refl _) ket000Real ket000Real := by
  refine ⟨0, 0, admissible_yes, ?_⟩
  have h : cz 0 ket000Real = ket000Real := by
    funext b
    by_cases hb : b = (0, 0, 0)
    · subst b; rfl
    · simp [cz, ket000Real, hb]
  simpa only [rot_yes, onBit_yes, Equiv.refl_apply, h] using one_yes

theorem distinct_no : ¬ distinctTest (Equiv.refl _) 0 ket000Real := by
  rintro ⟨s, t, h, _⟩
  have h' := h.2.2
  have ha : marginal (Equiv.refl _) 0 = 0 := by ext; simp [marginal]
  have hT : joint (Equiv.refl _) 0 = 0 := by ext; simp [joint]
  simp [ha, hT, radius_yes] at h'

theorem accepts_yes : accepts ket000Real ket000Real 0 := Or.inl ⟨rfl, zero_yes⟩
theorem accepts_no : ¬ accepts ket000Real ket000Real 3 := by simp [accepts]

theorem specialize_yes :
    specializeAt ket000Real wStateReal (MvPolynomial.X none) = Polynomial.X := by
  simp [specializeAt]
theorem specialize_no :
    specializeAt ket000Real wStateReal (MvPolynomial.X none) ≠ 0 := by
  rw [specialize_yes]
  exact Polynomial.X_ne_zero

theorem passes_yes : passes [[(MvPolynomial.X none, false)]] ket000Real wStateReal 0 := by
  simp [passes, specialize_yes]
theorem passes_no : ¬ passes [[(MvPolynomial.X none, true)]] ket000Real wStateReal 0 := by
  simp [passes, specialize_yes]

theorem samples_yes : samples [[(0, false)]] ket000Real wStateReal {0} := by
  simp [samples, specializeAt]
theorem samples_no : ¬ samples [[(MvPolynomial.X none, false)]] ket000Real wStateReal {1} := by
  intro h
  obtain ⟨s, hs, h'⟩ := h 0
  have hh := h' [(MvPolynomial.X none, false)] (by simp) (MvPolynomial.X none, false)
    (by simp) 0 specialize_no (by simp [specialize_yes])
  simp only [Finset.mem_singleton] at hs
  norm_num [hs] at hh

end

end ThreeGatesForRealThreeQubitConversion.Sanity
