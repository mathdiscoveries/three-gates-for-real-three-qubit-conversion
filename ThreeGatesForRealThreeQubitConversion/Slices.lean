/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.DoubleCoset

/-! # Gate actions on the rectangular matrix of slices and frame existence -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Matrix of the two BC columns. -/
abbrev Rect := Matrix PairBit (Fin 2) ℝ

theorem slice_eval (l : Line3) (x : Tensor3) (r : PairBit) (a : Fin 2) :
    slices l x r a = readABC l x (a,r) := rfl
theorem slice_inj (l : Line3) : Function.Injective (slices l) := by
  intro x y h
  apply read_inj l
  funext ⟨a,r⟩
  exact congrArg (fun M : Rect => M r a) h

theorem slice_A (l : Line3) (x : Tensor3) (s : ℝ) :
    slices l (act (l 2) s x) = slices l x * rot (-s) := by
  rw [← rot_T]
  ext r a
  simp only [slice_eval,act,read_bit,mul_apply]
  simp [onBit,bitAt,mul_comm]

theorem slice_BC (l : Line3) (x : Tensor3) (s t : ℝ) :
    slices l (bc l s t x) = K s t * slices l x := by
  ext ⟨i,j⟩ a
  simp only [slice_eval,bc,act,read_bit,mul_apply]
  simp [K,onBit,bitAt,Fintype.sum_prod_type]
  ring

theorem slice_cz (l : Line3) (x : Tensor3) :
    slices l (cz (l 2) x) = D * slices l x := by
  ext ⟨i,j⟩ a
  simp only [slice_eval,read_cz,mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [D,diag4,blocks,spin,cz,bitAt,Fintype.sum_prod_type]

theorem slice_layer (l : Line3) (x : Tensor3) (t : Fin 3 → ℝ) :
    slices l (layer t x) = K (t (l 1)) (t (l 0)) * slices l x * rot (-(t (l 2))) := by
  rw [layer_order l,slice_A]
  rw [← slice_BC]
  rfl

theorem one_matrix (l : Line3) (x y : Tensor3) :
    ryConverts [l 2] x y ↔ ∃ M s, singleBC M ∧ M * slices l x = slices l y * rot s := by
  constructor
  · rintro ⟨t,u,rfl⟩
    refine ⟨_,u (l 2)+t (l 2),⟨u (l 1),u (l 0),t (l 1),t (l 0),rfl⟩,?_⟩
    rw [slice_layer,slice_cz,slice_layer]
    simp only [Matrix.mul_assoc,← rot_add]
    simp
  · rintro ⟨_,s,⟨a,b,c,d,rfl⟩,h⟩
    obtain ⟨t,ht⟩ := layer_exists l 0 c d
    obtain ⟨u,hu⟩ := layer_exists l s a b
    refine ⟨t,u,slice_inj l ?_⟩
    rw [hu,ht,act_zero,slice_A]
    change slices l (bc l a b (cz (l 2) (bc l c d x))) * _ = _
    rw [slice_BC,slice_cz,slice_BC,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
      Matrix.mul_assoc,← rot_add,add_neg_cancel,rot_zero,Matrix.mul_one]

theorem repeated_matrix (l : Line3) (x y : Tensor3) (h : ryConverts [l 2,l 2] x y) :
    ∃ M s, oriented M ∧ M * slices l x = slices l y * rot s := by
  obtain ⟨t,u,v,rfl⟩ := h
  let A (r : Fin 3 → ℝ) := K (r (l 1)) (r (l 0))
  refine ⟨A v * D * A u * D * A t,v (l 2)+(u (l 2)+t (l 2)),⟨?_,?_⟩,?_⟩
  · exact ((((K_orth ..).mul D_orth).mul (K_orth ..)).mul D_orth).mul (K_orth ..)
  · simp [A,det_mul,(K_oriented _ _).2]
  · rw [slice_layer,slice_cz,slice_layer,slice_cz,slice_layer]
    simp only [A,Matrix.mul_assoc,← rot_add]
    simp

/-- Ordered column lengths for a radius between zero and one. -/
def len (r : ℝ) (j : Fin 2) := √((1+(if j=0 then r else -r))/2)
/-- Rectangular diagonal matrix of singular values in the first two rows. -/
def model (r : ℝ) : Rect := Matrix.of fun i j => if i=(0,j) then len r j else 0

theorem model_mul (M : Mat4) (r : ℝ) (i : PairBit) (j : Fin 2) :
    (M * model r) i j = M i (0,j) * len r j := by
  simp [mul_apply,model]

theorem frame_eq (l : Line3) (x : Tensor3) (H : Mat4) :
    frame l x H ↔ oriented H ∧ ∃ t, H * model (radius l x) = slices l x * rot t := by
  unfold frame
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  constructor
  · intro h; ext i j; rw [model_mul]; exact (h i j).symm
  · intro h i j; rw [← h,model_mul]; rfl

theorem radius_le (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) : radius l x ≤ 1 := by
  obtain ⟨z,_,hz,he,_⟩ := diagonalize l x hx
  linarith [(col_norm l z).trans hz,(col_diff l z).trans he,
    show 0 ≤ Quaternion.normSq (col l z 1) from Quaternion.normSq_nonneg]

theorem model_state (l : Line3) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ z : Tensor3, slices l z = model r ∧ z ⬝ᵥ z = 1 ∧ radius l z = r := by
  let z : Tensor3 := fun b => let c := (reorder l).symm b; model r c.2 c.1
  have h (b : Bits) : readABC l z b = model r b.2 b.1 := by
    change (let c := (reorder l).symm (reorder l b); model r c.2 c.1) = _
    simp
  have h0 : len r 0 ^ 2 = (1+r)/2 := by exact sq_sqrt (by positivity : 0 ≤ (1+r)/2)
  have h1 : len r 1 ^ 2 = (1 + -r)/2 := by
    exact sq_sqrt (by linarith : 0 ≤ (1 + -r)/2)
  refine ⟨z,Matrix.ext fun i j => h (j,i),?_,?_⟩
  · rw [← col_norm l]
    simp [col,h,model,Quaternion.normSq_def',h0,h1]
    ring
  · have e : slices l z = model r := Matrix.ext fun i j => h (j,i)
    rw [radius,e,det_fin_two]
    simp [mul_apply,model,← sq,h0,h1]
    rw [show 1 - 4 * ((1+r)/2 * ((1 + -r)/2)) = r^2 by ring,sqrt_sq hr]

theorem frame_exists (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) : ∃ H, frame l x H := by
  obtain ⟨z,hz,hn,hr⟩ := model_state l _ (radius_nonneg l x) (radius_le l x hx)
  obtain ⟨M,s,hM,he⟩ := repeated_matrix l z x (repeat_sufficient l z x hn hx hr)
  rw [hz] at he
  exact ⟨M,(frame_eq ..).mpr ⟨hM,s,he⟩⟩

end
end ThreeGatesForRealThreeQubitConversion
