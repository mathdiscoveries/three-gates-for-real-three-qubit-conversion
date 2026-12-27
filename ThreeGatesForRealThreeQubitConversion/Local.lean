/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Phase

/-! # Matching local phases, including zero coordinates -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem lift_phase (z w : ℂ) (h : ‖z‖^2 = ‖w‖^2) : ∃ t, ph t * z = w := by
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  refine ⟨w.arg-z.arg,?_⟩
  calc
    _ = ph (w.arg-z.arg) * (‖z‖ * ph z.arg) := by simp only [ph,Complex.norm_mul_exp_arg_mul_I]
    _ = ‖w‖ * ph w.arg := by rw [mul_left_comm,← ph_add,sub_add_cancel,hn]
    _ = w := Complex.norm_mul_exp_arg_mul_I w

theorem shift_solve (a b c d : ℝ) (h : a+b+c+d=0) :
    ∃ t, shift t 0=a ∧ shift t 1=b ∧ shift t 2=c ∧ shift t 3=d := by
  refine ⟨![-(a+d)/2,-(a+c)/2,-(a+b)/2],?_⟩
  norm_num [shift,coeffs]
  constructor
  · linarith
  constructor <;> [linarith; constructor <;> linarith]

theorem phases_solve (x y : Tensor3) (h : ∀ i, ‖coord x i‖^2 = ‖coord y i‖^2)
    (hp : phaseProduct x = phaseProduct y) : ryConverts [] x y := by
  choose r hr using fun i => lift_phase _ _ (h i)
  suffices H : ∃ a b c d, a+b+c+d=0 ∧ ph a * coord x 0 = coord y 0 ∧
      ph b * coord x 1 = coord y 1 ∧ ph c * coord x 2 = coord y 2 ∧ ph d * coord x 3 = coord y 3 by
    obtain ⟨a,b,c,d,hs,h0,h1,h2,h3⟩ := H
    obtain ⟨t,ha,hb,hc,hd⟩ := shift_solve a b c d hs
    refine ⟨t,coord_ext fun i => ?_⟩
    rw [coord_layer]
    fin_cases i <;> norm_num
    · rw [ha,h0]
    · rw [hb,h1]
    · rw [hc,h2]
    · rw [hd,h3]
  have van (i : Fin 4) (hi : coord x i = 0) (s : ℝ) : ph s * coord x i = coord y i := by
    rw [← hr i,hi,mul_zero,mul_zero]
  by_cases h0 : coord x 0 = 0
  · exact ⟨-(r 1+r 2+r 3),_,_,_,by ring,van _ h0 _,hr 1,hr 2,hr 3⟩
  by_cases h1 : coord x 1 = 0
  · exact ⟨_,-(r 0+r 2+r 3),_,_,by ring,hr 0,van _ h1 _,hr 2,hr 3⟩
  by_cases h2 : coord x 2 = 0
  · exact ⟨_,_,-(r 0+r 1+r 3),_,by ring,hr 0,hr 1,van _ h2 _,hr 3⟩
  let d := -(r 0+r 1+r 2)
  refine ⟨_,_,_,d,add_neg_cancel _,hr 0,hr 1,hr 2,?_⟩
  have he : ph (r 0) * ph (r 1) * ph (r 2) * ph d = 1 := by
    rw [← ph_add,← ph_add,← ph_add,show r 0+r 1+r 2+d=0 from add_neg_cancel _,ph_zero]
  have ne (i : Fin 4) : ph (r i) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne 0) h0)
    (mul_ne_zero (ne 1) h1)) (mul_ne_zero (ne 2) h2))
  rw [hr 0,hr 1,hr 2,← product_eq,← hp,product_eq,← hr 0,← hr 1,← hr 2]
  linear_combination (coord x 0 * coord x 1 * coord x 2 * coord x 3) * he

/-- Local rotations suffice exactly when both the signed correlations and
the complex phase product agree. -/
theorem zero_criterion (x y : RealUnit3) :
    ryConverts [] x y ↔ zeroTest x y := by
  constructor
  · rintro ⟨t,ht⟩
    rw [← ht]
    exact ⟨fun i => (yy_layer ..).symm,(product_layer ..).symm⟩
  · rintro ⟨h,hp⟩
    apply phases_solve _ _ _ hp
    intro i
    rw [coord_weight,coord_weight,unit_dot,unit_dot,h,h,h]

end
end ThreeGatesForRealThreeQubitConversion
