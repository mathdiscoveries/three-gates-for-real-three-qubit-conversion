/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Matching

/-! # Exact spectral thresholds for both three-slot words -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Scalar projection onto the direction of angle minus t. -/
def projection (a b t : ℝ) := a * cos t - b * sin t

theorem max_proj (a b : ℝ) :
    (∀ t, projection a b t ≤ √(a^2+b^2)) ∧
    (∃ t, projection a b t = √(a^2+b^2)) ∧ (∃ t, projection a b t = 0) := by
  obtain ⟨u,h,k⟩ := polar a b
  have eq (t : ℝ) : projection a b t = √(a^2+b^2)*cos (u+t) := by
    rw [projection,cos_add,mul_sub,← mul_assoc,h,← mul_assoc,k]
  refine ⟨fun t => ?_,⟨-u,by simp [eq]⟩,⟨π/2-u,by rw [eq,add_sub_cancel,cos_pi_div_two,mul_zero]⟩⟩
  rw [eq]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (cos_le_one _)

/-- Z component after AB, as a function of the initial A angle. -/
def zpart (a : Vec2) (s : ℝ) := projection (a 0) (a 1) (2*s)
/-- One coefficient of the joint term before the B angle is chosen. -/
def rowpart (T : Mat2) (s : ℝ) (j : Fin 2) := sin (2*s)*T 0 j + cos (2*s)*T 1 j
/-- Squared marginal length for the two rotation parameters. -/
def gain (a : Vec2) (T : Mat2) (s t : ℝ) :=
  zpart a s ^ 2 + projection (rowpart T s 0) (rowpart T s 1) (2*t) ^ 2
/-- Maximum of the squared length over the second rotation parameter. -/
def peak (a : Vec2) (T : Mat2) (s : ℝ) :=
  zpart a s ^ 2 + (rowpart T s 0 ^ 2 + rowpart T s 1 ^ 2)

theorem peak_fixed (a : Vec2) (T : Mat2) (s : ℝ) :
    (∀ t, gain a T s t ≤ peak a T s) ∧ ∃ t, gain a T s t = peak a T s := by
  let b := rowpart T s 0
  let c := rowpart T s 1
  constructor
  · intro t
    apply add_le_add_right
    change projection b c (2*t) ^ 2 ≤ b^2 + c^2
    unfold projection
    linear_combination (b^2+c^2) * sin_sq_add_cos_sq (2*t) +
      sq_nonneg (b*sin (2*t)+c*cos (2*t))
  · obtain ⟨t,h⟩ := (max_proj b c).2.1
    refine ⟨t/2,?_⟩
    unfold gain peak
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), h, sq_sqrt (by positivity)]

theorem peak_angle (l : Line3) (x : Tensor3) (s : ℝ) :
    let L := spectralMatrix l x
    peak (marginal l x) (joint l x) s =
      (L 0 0 + L 1 1 + projection (L 0 0-L 1 1) (2*L 0 1) (2*(2*s)))/2 := by
  dsimp only
  simp [peak,zpart,rowpart,projection,spectralMatrix,mul_apply,vecMulVec,J]
  rw [cos_two_mul' (2*s),sin_two_mul (2*s)]
  linear_combination (1/2) * ((marginal l x 0)^2+(marginal l x 1)^2+
    (joint l x 0 0)^2+(joint l x 0 1)^2+(joint l x 1 0)^2+(joint l x 1 1)^2) *
    sin_sq_add_cos_sq (2*s)

theorem peak_limit (l : Line3) (x : Tensor3) :
    (∀ s, peak (marginal l x) (joint l x) s ≤ spectralLimit l x) ∧
    ∃ s, peak (marginal l x) (joint l x) s = spectralLimit l x := by
  let L := spectralMatrix l x
  obtain ⟨h,⟨t,ht⟩,_⟩ := max_proj (L 0 0 - L 1 1) (2*L 0 1)
  rw [mul_pow (2:ℝ),show (2:ℝ)^2 = 4 by norm_num] at h ht
  constructor
  · intro s
    rw [peak_angle]
    exact div_le_div_of_nonneg_right (add_le_add_right (h _) _) (by norm_num : (0:ℝ) ≤ 2)
  · refine ⟨t/4,?_⟩
    rw [peak_angle,show 2*(2*(t/4))=t by ring,ht]
    rfl

theorem gain_range (l : Line3) (x : Tensor3) (r : ℝ) :
    (∃ s t, gain (marginal l x) (joint l x) s t = r^2) ↔ r^2 ≤ spectralLimit l x := by
  let a := marginal l x
  let T := joint l x
  constructor
  · rintro ⟨s,t,h⟩
    rw [← h]
    exact ((peak_fixed a T s).1 t).trans ((peak_limit l x).1 s)
  · intro h
    obtain ⟨s,hs⟩ := (peak_limit l x).2
    obtain ⟨t,ht⟩ := (peak_fixed a T s).2
    obtain ⟨u,hu⟩ := (max_proj (a 0) (a 1)).2.2
    obtain ⟨v,hv⟩ := (max_proj (rowpart T (u/2) 0) (rowpart T (u/2) 1)).2.2
    have hz : gain a T (u/2) (v/2) = 0 := by
      simp [gain,zpart,mul_div_cancel₀,hu,hv]
    have hc : Continuous (fun p : ℝ × ℝ => gain a T p.1 p.2) := by
      unfold gain zpart rowpart projection
      fun_prop
    obtain ⟨⟨i,j⟩,hij⟩ := intermediate_value_univ (u/2,v/2) (s,t) hc
      (show r^2 ∈ Set.Icc _ _ from ⟨hz.symm ▸ sq_nonneg r, h.trans_eq (ht.trans hs).symm⟩)
    exact ⟨i,j,hij⟩

theorem forward_iff (l : Line3) (x y : RealUnit3) :
    ryConverts [l 0,l 2,l 2] x y ↔ radius l y ^ 2 ≤ spectralLimit l x := by
  rw [first_ab,← gain_range]
  apply exists_congr
  intro s
  apply exists_congr
  intro t
  have hn := (initial_dot l x s t).trans (unit_dot x)
  have hr : ryConverts [l 2,l 2] (initial l x s t) y ↔ radius l (initial l x s t) = radius l y :=
    ⟨spectator l hn (by simp),repeat_sufficient l _ _ hn (unit_dot y)⟩
  rw [hr,initial_iff l _ _ (unit_dot x)]
  simp only [admissible,axis_unit,true_and]
  simp [gain,projection,zpart,rowpart,mulVec,dotProduct,J,axis]
  ring_nf

/-- Exact spectral thresholds for forward and reversed words. -/
theorem spectral_criteria (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 0, l 2, l 2] x y ↔ radius l y ^ 2 ≤ spectralLimit l x) ∧
    (ryConverts [l 2, l 2, l 0] x y ↔ radius l x ^ 2 ≤ spectralLimit l y) :=
  ⟨forward_iff l x y, Iff.trans ⟨fun h => backwards h,fun h => backwards h⟩ (forward_iff l y x)⟩

theorem limit_lower (l : Line3) (x : RealUnit3) : radius l x ^ 2 ≤ spectralLimit l x := by
  obtain ⟨t,h⟩ := (max_proj (marginal l x 0) (marginal l x 1)).2.1
  apply le_trans _ ((peak_limit l x).1 (t/2))
  unfold peak zpart
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),h,← radius_formula l _ (unit_dot x)]
  exact le_add_of_nonneg_right (by positivity)

/-- The two weak orderings and the shorter word available at a tie. -/
theorem ordered_conversion (l : Line3) (x y : RealUnit3) :
    (radius l y ≤ radius l x → ryConverts [l 0, l 2, l 2] x y) ∧
    (radius l x ≤ radius l y → ryConverts [l 2, l 2, l 0] x y) ∧
    (radius l x = radius l y → ryConverts [l 2, l 2] x y) := by
  refine ⟨fun h => (forward_iff l x y).mpr ?_,fun h => (spectral_criteria l x y).2.mpr ?_,
    repeat_sufficient l _ _ (unit_dot x) (unit_dot y)⟩
  · exact (pow_le_pow_left₀ (radius_nonneg ..) h 2).trans (limit_lower l x)
  · exact (pow_le_pow_left₀ (radius_nonneg ..) h 2).trans (limit_lower l y)

theorem upper (l : Line3) (x y : RealUnit3) : ∃ w : List Edge3, w.length = 3 ∧
    (∀ e ∈ w, e ∈ l.edges) ∧ ryConverts w x y := by
  rcases le_total (radius l y) (radius l x) with h|h
  · exact ⟨[l 0,l 2,l 2],rfl,by simp [Line3.edges],(ordered_conversion l x y).1 h⟩
  · exact ⟨[l 2,l 2,l 0],rfl,by simp [Line3.edges],(ordered_conversion l x y).2.1 h⟩

end
end ThreeGatesForRealThreeQubitConversion
