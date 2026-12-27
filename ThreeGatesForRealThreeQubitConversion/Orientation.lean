/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Local
public import ThreeGatesForRealThreeQubitConversion.Slices

/-! # The phase-sensitive orientation example -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open scoped ComplexConjugate

/-- Simultaneous Z reflections, used for comparison of invariants only. -/
def reflect3 (x : Tensor3) :=
  onBit 2 (spin 0) (onBit 1 (spin 0) (onBit 0 (spin 0) x))

theorem reflected_norm (x : Tensor3) : reflect3 x ⬝ᵥ reflect3 x = x ⬝ᵥ x := by
  have hz (i : Fin 3) (y : Tensor3) :
      onBit i (spin 0) y ⬝ᵥ onBit i (spin 0) y = y ⬝ᵥ y := by
    have h : (spin 0)ᵀ * spin 0 = 1 := by
      ext j k; fin_cases j <;> fin_cases k <;> simp [spin,mul_apply]
    rw [bit_adjoint,← bit_mul,h,bit_one]
  rw [reflect3,hz,hz,hz]

theorem reflected_coord (x : Tensor3) (a b c : ℝ) :
    phaseCoord (reflect3 x) a b c = conj (phaseCoord x a b c) := by
  apply Complex.ext <;>
    norm_num [reflect3,spin,onBit,bitAt,phaseCoord,Fintype.sum_prod_type]

theorem reflected_product (x : Tensor3) : phaseProduct (reflect3 x) = conj (phaseProduct x) := by
  simp only [phaseProduct,reflected_coord,map_mul]

theorem reflected_yy (e : Edge3) (x : Tensor3) : yy e (reflect3 x) = yy e x := by
  fin_cases e <;>
    simp [yy,reflect3,onBit,bitAt,dotProduct,J,spin,Fintype.sum_prod_type]

theorem incident_sign (i e : Edge3) (h : i ≠ e) (x : Tensor3) :
    yy e (onBit i (spin 0) x) = -yy e x := by
  fin_cases i <;> fin_cases e <;>
    simp_all [yy,onBit,bitAt,dotProduct,J,spin,Fintype.sum_prod_type] <;> ring

theorem reflected_marginal (i : Edge3) (x : Tensor3) :
    (reflect3 x ⬝ᵥ onBit i (spin 0) (reflect3 x)) = x ⬝ᵥ onBit i (spin 0) x ∧
    (reflect3 x ⬝ᵥ onBit i (spin 1) (reflect3 x)) = -(x ⬝ᵥ onBit i (spin 1) x) := by
  fin_cases i <;> constructor <;>
    simp [reflect3,onBit,bitAt,dotProduct,spin,Fintype.sum_prod_type] <;> ring

theorem reflected_det (l : Line3) (x : RealUnit3) :
    ((slices l (reflect3 x))ᵀ * slices l (reflect3 x)).det =
    ((slices l x)ᵀ * slices l x).det := by
  have det (z : Tensor3) (hz : z ⬝ᵥ z=1) : 1-4*((slices l z)ᵀ*slices l z).det =
      (marginal l z 0)^2 + (marginal l z 1)^2 := by
    rw [← col_diff,← col_cross]
    conv_lhs => lhs; rw [show (1:ℝ) = (z ⬝ᵥ z)^2 by simp [hz],← col_norm l]
    simp [slice_eval,det_fin_two,mul_apply,Fintype.sum_prod_type,Quaternion.normSq_def',col]
    ring
  have a := det _ (unit_dot x)
  have b := det _ ((reflected_norm _).trans (unit_dot x))
  unfold marginal at a b
  rw [(reflected_marginal ..).1,(reflected_marginal ..).2,neg_sq] at b
  linarith

/-- Binary determinant pencil at the middle label. -/
def pen (x : Tensor3) (u v : ℝ) :=
  (u*x (0,0,0)+v*x (0,1,0))*(u*x (1,0,1)+v*x (1,1,1)) -
  (u*x (0,0,1)+v*x (0,1,1))*(u*x (1,0,0)+v*x (1,1,0))

/-- Discriminant of the determinant pencil. -/
def cayley (x : Tensor3) :=
  (pen x 1 1 - pen x 1 0 - pen x 0 1)^2 - 4*pen x 1 0*pen x 0 1

theorem reflected_pen (x : Tensor3) (u v : ℝ) : pen (reflect3 x) u v = pen x u (-v) := by
  simp [reflect3,onBit,bitAt,spin,pen]
  ring

theorem reflected_cayley (x : Tensor3) : cayley (reflect3 x) = cayley x := by
  simp only [cayley,reflected_pen]
  unfold pen
  ring

theorem yy_pencil (x : Tensor3) : yy 1 x = -2*pencil x := by
  simp [yy,pencil,detB,dotProduct,Fintype.sum_prod_type,onBit,J,bitAt]
  ring

theorem raw_phase : phaseProduct (√204 • sampleX) = 40272 + 2304 * Complex.I := by
  have h (b : Bits) : (√204 • sampleX) b = 1+4*(b.1.val:ℝ)+2*b.2.1.val+b.2.2.val := by
    simp only [Pi.smul_apply,smul_eq_mul,sampleX]
    field_simp
  apply Complex.ext <;> norm_num [phaseProduct,phaseCoord,Fintype.sum_prod_type,h]

theorem phase_scale (c : ℝ) (x : Tensor3) :
    phaseProduct (c • x) = (c:ℂ)^4 * phaseProduct x := by
  have h (a b d : ℝ) : phaseCoord (c • x) a b d = c * phaseCoord x a b d := by
    unfold phaseCoord
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_assoc]
  simp only [phaseProduct,h]
  ring

theorem orientation_witness : ¬ ryConverts [] sampleX (reflect3 sampleX) := by
  rintro ⟨t,ht⟩
  have h := product_layer sampleX t
  rw [ht] at h
  have e : phaseProduct (reflect3 (√204 • sampleX)) = phaseProduct (√204 • sampleX) := by
    rw [reflected_product,phase_scale,map_mul,map_pow,Complex.conj_ofReal,← reflected_product,h]
  rw [reflected_product,raw_phase] at e
  have g := congrArg Complex.im e
  norm_num at g

end
end ThreeGatesForRealThreeQubitConversion
