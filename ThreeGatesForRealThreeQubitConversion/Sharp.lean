/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Spectrum

/-! # A vanishing correlation for short preparations -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem J_act (i j : Fin 3) (t : ℝ) (x : Tensor3) :
    onBit i J (act j t x) = act j t (onBit i J x) := by
  by_cases h : i=j
  · subst i
    have hJ : J * rot t = rot t * J := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_apply,J,rot]
    unfold act
    rw [← bit_mul,hJ,bit_mul]
  exact bit_swap h ..

theorem J_layer (i : Fin 3) (t : Fin 3 → ℝ) (x : Tensor3) :
    onBit i J (layer t x) = layer t (onBit i J x) := by
  change onBit i J (act 2 (t 2) (act 1 (t 1) (act 0 (t 0) x))) = _
  rw [J_act,J_act,J_act]
  rfl

theorem yy_layer (e : Edge3) (t : Fin 3 → ℝ) (x : Tensor3) : yy e (layer t x) = yy e x := by
  unfold yy
  rw [J_layer,J_layer,layer_dot]

/-- Vanishing of the slice with the specified bit set. -/
def supported (e : Edge3) (x : Tensor3) := ∀ b, bitAt b e = 1 → x b = 0
/-- A rotation of a state supported on bit value zero at the specified label. -/
def separate (e : Edge3) (x : Tensor3) := ∃ t y, supported e y ∧ x = act e t y

theorem keep_act (e i : Edge3) (t : ℝ) {x : Tensor3} (h : separate e x) :
    separate e (act i t x) := by
  obtain ⟨s,y,hy,rfl⟩ := h
  by_cases hi : i=e
  · subst i; exact ⟨t+s,y,hy,(act_add ..).symm⟩
  refine ⟨s,act i t y,?_,bit_swap hi ..⟩
  intro b hb
  have hz (j : Fin 2) : y (replaceBit b i j) = 0 := hy _ (by
    fin_cases i <;> fin_cases e <;> simp_all [replaceBit,bitAt])
  change (∑ j, rot t (bitAt b i) j * y (replaceBit b i j)) = 0
  simp [hz]

theorem keep_layer (e : Edge3) (t : Fin 3 → ℝ) {x : Tensor3} (h : separate e x) :
    separate e (layer t x) := keep_act e 2 _ (keep_act e 1 _ (keep_act e 0 _ h))

theorem keep_cz (e : Edge3) {x : Tensor3} (h : separate e x) : separate e (cz e x) := by
  obtain ⟨s,y,hy,rfl⟩ := h
  refine ⟨s,cz e y,?_,(commute_cz ..).symm⟩
  intro b hb
  simp [cz,hy b hb]

theorem ket_sep (e : Edge3) : separate e ket000Real := by
  refine ⟨0,ket000Real,?_,(act_zero ..).symm⟩
  intro b hb
  unfold ket000Real
  split
  · subst b; fin_cases e <;> simp [bitAt] at hb
  · rfl

/-- For distinct edges the proof uses the outer vertices. For a repeated edge
it uses a pair incident to the separated label. -/
theorem after_last (e f : Edge3) {x : Tensor3} (h : separate e x) :
    ∃ i, yy i (cz f x) = 0 := by
  obtain ⟨s,y,hy,rfl⟩ := h
  let z : Tensor3 := fun b => if bitAt b e = 1 then 0 else y b
  have hz : y=z := by
    funext b
    unfold z
    split
    · exact hy b (by assumption)
    · rfl
  rw [hz]
  refine ⟨if e=f then e+1 else if e≠0 ∧ f≠0 then 0 else if e≠1 ∧ f≠1 then 1 else 2,?_⟩
  unfold z
  fin_cases e <;> fin_cases f <;>
    norm_num [yy,dotProduct,Fintype.sum_prod_type,onBit,J,cz,bitAt,act,rot] <;> ring

theorem zero_short {w : List Edge3} {y : Tensor3} (hw : w.length ≤ 2)
    (h : ryConverts w ket000Real y) : ∃ i, yy i y = 0 := by
  cases w with
  | nil =>
    obtain ⟨t,rfl⟩ := h
    exact ⟨0, by rw [yy_layer]; norm_num [yy,dotProduct,Fintype.sum_prod_type,onBit,J,bitAt,ket000Real]⟩
  | cons e w =>
    obtain ⟨t,h⟩ := (cons_iff e).mp h
    cases w with
    | nil =>
      obtain ⟨u,rfl⟩ := h
      obtain ⟨i,hi⟩ := after_last e e (keep_layer e t (ket_sep e))
      exact ⟨i,(yy_layer ..).trans hi⟩
    | cons f w =>
      have : w = [] := by simpa using hw
      subst w
      obtain ⟨u,v,rfl⟩ := h
      obtain ⟨i,hi⟩ := after_last e f (keep_layer e u (keep_cz e (keep_layer e t (ket_sep e))))
      exact ⟨i,(yy_layer ..).trans hi⟩

theorem w_yy (e : Edge3) : yy e wStateReal = 2/3 := by
  fin_cases e <;> norm_num [yy,dotProduct,Fintype.sum_prod_type,wStateReal,onBit,bitAt,J] <;>
    ring_nf <;> rw [inv_pow,Real.sq_sqrt (by norm_num)] <;> norm_num

/-- At most three CZs on any prescribed line suffice for each ordered pair
of signed real unit tensors. Even with all edges, preparation with at most two CZs
fails from 000 to W. -/
theorem real_line_conversion :
    (∀ l : Line3, ∀ x y : RealUnit3, ∃ w : List Edge3, w.length ≤ 3 ∧
      (∀ e ∈ w, e ∈ l.edges) ∧ ryConverts w x y) ∧
    (∀ w : List Edge3, w.length ≤ 2 → ¬ ryConverts w ket000Real wStateReal) := by
  constructor
  · intro l x y
    obtain ⟨w,h,p⟩ := upper l x y
    exact ⟨w,h.le,p⟩
  · intro w hw h
    obtain ⟨e,he⟩ := zero_short hw h
    rw [w_yy] at he
    norm_num at he

end
end ThreeGatesForRealThreeQubitConversion
