/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Spinors

/-! # Signed expectation values and invariance under spectator gates -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Quaternion
theorem bit_adjoint (i : Fin 3) (U : Mat2) (x y : Tensor3) :
    onBit i U x ⬝ᵥ y = x ⬝ᵥ onBit i Uᵀ y := by
  fin_cases i <;> simp [dotProduct,Fintype.sum_prod_type,onBit,bitAt] <;> ring

theorem rot_T (t : ℝ) : (rot t)ᵀ = rot (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

theorem act_dot (i : Fin 3) (t : ℝ) (x y : Tensor3) :
    act i t x ⬝ᵥ act i t y = x ⬝ᵥ y := by
  rw [act,bit_adjoint,rot_T,← bit_mul,← rot_add,neg_add_cancel,rot_zero,bit_one]

theorem layer_dot (t : Fin 3 → ℝ) (x y : Tensor3) :
    layer t x ⬝ᵥ layer t y = x ⬝ᵥ y := by
  unfold layer
  exact (act_dot _ _ _ _).trans ((act_dot _ _ _ _).trans (act_dot _ _ _ _))

theorem cz_dot (i : Edge3) (x y : Tensor3) : cz i x ⬝ᵥ cz i y = x ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro b _
  unfold cz
  split <;> simp

theorem read_dot (l : Line3) (x y : Tensor3) :
    readABC l x ⬝ᵥ readABC l y = x ⬝ᵥ y := Equiv.sum_comp (reorder l) (fun b => x b * y b)

theorem unit_dot (x : RealUnit3) : x.val ⬝ᵥ x.val = 1 := by
  simpa only [dotProduct,sq] using x.property

theorem bit_linear (i : Fin 3) (r s : ℝ) (M N : Mat2) (x : Tensor3) :
    onBit i (r • M + s • N) x = r • onBit i M x + s • onBit i N x := by
  funext b
  simp [onBit]
  ring

theorem bit_right (i : Fin 3) (r s : ℝ) (M : Mat2) (x y : Tensor3) :
    onBit i M (r • x + s • y) = r • onBit i M x + s • onBit i M y := by
  funext b
  simp [onBit]
  ring

theorem spin_rot (i : Fin 2) (t : ℝ) :
    (rot t)ᵀ * spin i * rot t =
      (if i=0 then cos (2*t) else sin (2*t)) • spin 0 +
      (if i=0 then -sin (2*t) else cos (2*t)) • spin 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [mul_apply,spin,rot,cos_two_mul',sin_two_mul] <;> ring

theorem commute_cz (i : Edge3) (U : Mat2) (x : Tensor3) :
    onBit i U (cz i x) = cz i (onBit i U x) := by
  funext b
  fin_cases i <;> simp [onBit,cz,bitAt]

theorem marginal_other (l : Line3) (x : Tensor3) {i : Fin 3} (hi : i ≠ l 2) (t : ℝ) :
    marginal l (act i t x) = marginal l x := by
  funext k
  unfold marginal act
  rw [bit_swap hi.symm]
  exact act_dot ..

theorem marginal_cz (l : Line3) (x : Tensor3) :
    marginal l (cz (l 2) x) = marginal l x := by
  funext k
  unfold marginal
  rw [commute_cz,cz_dot]

theorem marginal_rot (l : Line3) (x : Tensor3) (s : ℝ) (i : Fin 2) :
    marginal l (act (l 2) s x) i =
    (if i=0 then cos (2*s) else sin (2*s)) * marginal l x 0 +
    (if i=0 then -sin (2*s) else cos (2*s)) * marginal l x 1 := by
  unfold marginal act
  rw [bit_adjoint,← bit_mul,← bit_mul,spin_rot,bit_linear,dotProduct_add,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem col_norm (l : Line3) (x : Tensor3) :
    normSq (col l x 0) + normSq (col l x 1) = x ⬝ᵥ x := by
  rw [← read_dot l]
  simp [col,normSq_def',dotProduct,Fintype.sum_prod_type]
  ring

theorem col_diff (l : Line3) (x : Tensor3) :
    normSq (col l x 0) - normSq (col l x 1) = marginal l x 0 := by
  unfold marginal
  rw [← read_dot l,read_bit]
  simp [col,normSq_def',dotProduct,Fintype.sum_prod_type,spin,onBit,bitAt]
  ring

theorem col_cross (l : Line3) (x : Tensor3) :
    2 * (col l x 1 * star (col l x 0)).re = marginal l x 1 := by
  unfold marginal
  rw [← read_dot l,read_bit]
  simp [col,dotProduct,Fintype.sum_prod_type,spin,onBit,bitAt]
  ring

theorem radius_formula (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) :
    radius l x = √((marginal l x 0)^2 + (marginal l x 1)^2) := by
  rw [radius,← col_diff,← col_cross ]
  conv_lhs => arg 1; lhs; rw [show (1:ℝ) = (x ⬝ᵥ x)^2 by simp [hx],← col_norm l]
  have hs : slices l x = Matrix.of (fun bc a => readABC l x (a,bc)) := rfl
  rw [hs]
  congr 1
  simp [det_fin_two,mul_apply,Fintype.sum_prod_type,normSq_def',col]
  ring

theorem radius_sq (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) :
    radius l x ^ 2 = (marginal l x 0)^2 + (marginal l x 1)^2 := by
  rw [radius_formula l x hx,sq_sqrt (by positivity)]

theorem radius_nonneg (l : Line3) (x : Tensor3) : 0 ≤ radius l x := sqrt_nonneg _

theorem radius_layer (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) (t : Fin 3 → ℝ) :
    radius l (layer t x) = radius l x := by
  rw [radius_formula l _ (by rw [layer_dot,hx]), radius_formula l x hx,layer_order l,
    marginal_rot,marginal_rot,marginal_other l _ (l.injective.ne (by decide : (1:Fin 3) ≠ 2)),
    marginal_other l _ (l.injective.ne (by decide : (0:Fin 3) ≠ 2))]
  congr 1
  simp
  linear_combination ((marginal l x 0)^2 + (marginal l x 1)^2) * sin_sq_add_cos_sq (2*t (l 2))

theorem radius_bc (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) :
    radius l (cz (l 2) x) = radius l x := by
  rw [radius_formula l _ (by rw [cz_dot,hx]),radius_formula l x hx,marginal_cz]

end
end ThreeGatesForRealThreeQubitConversion
