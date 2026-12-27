/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Preparation

/-! # Complex Y coordinates and local rotations -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Complex unit phase at angle s. -/
def ph (s : ℝ) := Complex.exp ((s : ℂ) * Complex.I)
theorem ph_add (s t : ℝ) : ph (s+t) = ph s * ph t := by
  rw [ph,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl
@[simp] theorem ph_zero : ph 0 = 1 := by simp [ph]

/-- Four Y coordinates for the positive-product sign triples in product order. -/
def coord (x : Tensor3) : Fin 4 → ℂ :=
  ![phaseCoord x 1 1 1, phaseCoord x 1 (-1) (-1),
    phaseCoord x (-1) 1 (-1),phaseCoord x (-1) (-1) 1]

/-- Negatives of the four sign triples indexed by physical label. -/
def coeffs (i : Fin 4) : Fin 3 → ℝ :=
  ![![-1,-1,-1],![1,1,-1],![1,-1,1],![-1,1,1]] i

theorem coord_ext {x y : Tensor3} (h : ∀ i, coord x i = coord y i) : x=y := by
  have e (i : Fin 4) := congrArg Complex.re (h i)
  have f (i : Fin 4) := congrArg Complex.im (h i)
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  have p := f 0
  have q := f 1
  have r := f 2
  have s := f 3
  norm_num [coord,phaseCoord,Fintype.sum_prod_type] at a b c d p q r s
  funext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> linarith!

theorem coord_weight (x : Tensor3) (i : Fin 4) :
    ‖coord x i‖^2 = x ⬝ᵥ x - coeffs i 0 * yy 0 x - coeffs i 1 * yy 1 x -
      coeffs i 2 * yy 2 x := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  fin_cases i <;>
    norm_num [coord,coeffs,phaseCoord,yy,J,dotProduct,Fintype.sum_prod_type,onBit,bitAt] <;> ring

theorem coord_step (x : Tensor3) (i : Fin 4) (j : Fin 3) (t : ℝ) :
    coord (act j t x) i = ph (coeffs i j * t) * coord x i := by
  rw [ph,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [coord,coeffs,phaseCoord,Fintype.sum_prod_type,act,onBit,rot,bitAt] <;> ring

/-- Change in phase angle induced by a layer. -/
def shift (t : Fin 3 → ℝ) (i : Fin 4) :=
  coeffs i 2 * t 2 + (coeffs i 1 * t 1 + coeffs i 0 * t 0)

theorem coord_layer (x : Tensor3) (i : Fin 4) (t : Fin 3 → ℝ) :
    coord (layer t x) i = ph (shift t i) * coord x i := by
  change coord (act 2 _ (act 1 _ (act 0 _ x))) i = _
  rw [coord_step,coord_step,coord_step,shift,ph_add,ph_add]
  simp only [mul_assoc]

theorem shift_sum (t : Fin 3 → ℝ) :
    shift t 0 + shift t 1 + shift t 2 + shift t 3 = 0 := by
  norm_num [shift,coeffs]
  ring

theorem product_eq (x : Tensor3) :
    phaseProduct x = coord x 0 * coord x 1 * coord x 2 * coord x 3 := rfl

theorem product_layer (x : Tensor3) (t : Fin 3 → ℝ) :
    phaseProduct (layer t x) = phaseProduct x := by
  simp only [product_eq,coord_layer]
  have h := congrArg ph (shift_sum t)
  simp only [ph_add,ph_zero] at h
  linear_combination (coord x 0 * coord x 1 * coord x 2 * coord x 3) * h

end
end ThreeGatesForRealThreeQubitConversion
