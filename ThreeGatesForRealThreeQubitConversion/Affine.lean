/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Skew

/-! # Affine dependence of the frame traces on the sum and difference angles -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- In-plane rotation and complementary reflection in frame coordinates. -/
def Wblock (u v : ℝ) := diag4 (rot u) (rot v * spin 0)

theorem transfer_eq (H G : Mat4) (u v : ℝ) :
    transfer H G u v = G * Wblock u v * Hᵀ := by
  unfold transfer
  congr 2
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [Wblock,diag4,blocks]

/-- Unnormalized Frobenius inner product. -/
def ip4 (A B : Mat4) := (Aᵀ * B).trace

/-- Traces testing the two conjugated quarter turns against the exchanged axes. -/
def checkPair (U : Mat4) := (ip4 Q (conj4 U P),ip4 P (conj4 U Q))

theorem traces_eq (H G : Mat4) (u v : ℝ) :
    traces H G u v = checkPair (transfer H G u v) := by
  simp only [traces,checkPair,ip4,conj4,P,Q,Matrix.mul_assoc]

theorem ip_conj (M A B : Mat4) : ip4 A (conj4 M B) = ip4 (conj4 Mᵀ A) B := by
  simp only [ip4,conj4,transpose_mul,transpose_transpose,← Matrix.mul_assoc]
  rw [trace_mul_comm _ Mᵀ]
  simp only [Matrix.mul_assoc]

theorem form_inner (x y z a b c d : ℝ) (h : d^2=1) :
    ip4 (form d x y z) (form d a b c) = 4*(x*a+y*b+z*c) := by
  simp [ip4,trace,mul_apply,Fintype.sum_prod_type,form,blocks]
  linear_combination 2*(x*a+y*b+z*c)*h

theorem block_0 (u v x y z : ℝ) :
    conj4 (Wblock u v) (form (1) x y z) =
      form (-1) x (cos (v+u)*y + sin (v+u)*z)
        (sin (v+u)*y - cos (v+u)*z) := by
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [conj4,Wblock,diag4,form,blocks,rot,spin,mul_apply,Fintype.sum_prod_type,
      cos_add,sin_add] <;>
    first | ring1 | linear_combination x * sin_sq_add_cos_sq u |
      linear_combination -x * sin_sq_add_cos_sq u |
      linear_combination x * sin_sq_add_cos_sq v |
      linear_combination -x * sin_sq_add_cos_sq v

theorem block_1 (u v x y z : ℝ) :
    conj4 (Wblock u v) (form (-1) x y z) =
      form (1) x (cos (v-u)*y + sin (v-u)*z)
        (sin (v-u)*y - cos (v-u)*z) := by
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [conj4,Wblock,diag4,form,blocks,rot,spin,mul_apply,Fintype.sum_prod_type,
      cos_sub,sin_sub] <;>
    first | ring1 | linear_combination x * sin_sq_add_cos_sq u |
      linear_combination -x * sin_sq_add_cos_sq u |
      linear_combination x * sin_sq_add_cos_sq v |
      linear_combination -x * sin_sq_add_cos_sq v

theorem Pcoords {H : Mat4} (h : oriented H) :
    ∃ x y z, x^2+y^2+z^2=1 ∧ conj4 Hᵀ P = form 1 x y z :=
  classify (conj_orth (orth.transp h.1) P_props.1) (skew_conj P_props.2 _) 1 (by norm_num)
    (by rw [pf_P,det_transpose,h.2])

theorem Qcoords {H : Mat4} (h : oriented H) :
    ∃ x y z, x^2+y^2+z^2=1 ∧ conj4 Hᵀ Q = form (-1) x y z :=
  classify (conj_orth (orth.transp h.1) Q_props.1) (skew_conj Q_props.2 _) (-1) (by norm_num)
    (by rw [pf_Q,det_transpose,h.2,neg_neg])

/-- The first frame trace uses the sum angle and the second the difference. -/
theorem affine_traces (H G : Mat4) (hH : oriented H) (hG : oriented G) :
    ∃ a b c d e f : ℝ, ∀ u v : ℝ,
      traces H G u v = (a + b * Real.cos (v + u) + c * Real.sin (v + u),
        d + e * Real.cos (v - u) + f * Real.sin (v - u)) := by
  obtain ⟨x,y,z,_,h⟩ := Pcoords hH
  obtain ⟨a,b,c,_,g⟩ := Qcoords hG
  obtain ⟨r,s,t,_,j⟩ := Qcoords hH
  obtain ⟨d,e,f,_,k⟩ := Pcoords hG
  refine ⟨4*a*x,4*(b*y-c*z),4*(b*z+c*y),4*d*r,4*(e*s-f*t),4*(e*t+f*s),?_⟩
  intro u v
  simp only [traces_eq,transfer_eq,checkPair,conj_mul,ip_conj G,h,g,j,k,block_0,block_1]
  rw [form_inner _ _ _ _ _ _ _ (by norm_num),form_inner _ _ _ _ _ _ _ (by norm_num)]
  congr 1 <;> ring

end
end ThreeGatesForRealThreeQubitConversion
