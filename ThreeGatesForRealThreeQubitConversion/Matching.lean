/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Expectations

/-! # Matching spectra and reducing a distinct first gate to two angles -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Quaternion
theorem local_before {x y z : Tensor3} {w : List Edge3} (h : ryConverts [] x y)
    (g : ryConverts w y z) : ryConverts w x z := join h g

theorem local_after {x y z : Tensor3} {w : List Edge3} (h : ryConverts w x y)
    (g : ryConverts [] y z) : ryConverts w x z := by simpa using join h g

theorem diagonalize (l : Line3) (x : Tensor3) (hx : x ⬝ᵥ x = 1) :
    ∃ z, ryConverts [] x z ∧ z ⬝ᵥ z = 1 ∧ marginal l z 0 = radius l x ∧ marginal l z 1 = 0 := by
  obtain ⟨t,ht,hs⟩ := polar (marginal l x 0) (marginal l x 1)
  rw [← radius_formula l x hx] at ht hs
  refine ⟨act (l 2) (-t/2) x,⟨_,single ..⟩,(act_dot ..).trans hx,?_⟩
  rw [marginal_rot,marginal_rot,show 2*(-t/2) = -t by ring]
  simp [← ht,← hs]
  constructor
  · linear_combination radius l x * sin_sq_add_cos_sq t
  · ring

theorem repeat_sufficient (l : Line3) (x y : Tensor3) (hx : x ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ y = 1) (h : radius l x = radius l y) : ryConverts [l 2,l 2] x y := by
  obtain ⟨z,hz,az,bz,cz'⟩ := diagonalize l x hx
  obtain ⟨w,hw,aw,bw,cw⟩ := diagonalize l y hy
  refine local_before hz (local_after ?_ (backwards hw))
  have z1 := (col_norm l z).trans az
  have w1 := (col_norm l w).trans aw
  have z2 := (col_diff l z).trans bz
  have w2 := (col_diff l w).trans bw
  obtain ⟨u,v,hu,hv,h0,h1⟩ := matchPair (col l z 0) (col l z 1) (col l w 0) (col l w 1)
    (by linarith [radius_nonneg l x]) (by linarith) (by linarith)
    (by linarith [col_cross l z]) (by linarith [col_cross l w])
  apply synthesize l z w u v hu hv
  intro i
  fin_cases i <;> assumption

theorem spectator (l : Line3) {x y : Tensor3} (hx : x ⬝ᵥ x = 1)
    {w : List Edge3} (hw : ∀ e ∈ w, e = l 2) (h : ryConverts w x y) :
    radius l x = radius l y := by
  induction w generalizing x with
  | nil => obtain ⟨t,rfl⟩ := h; exact (radius_layer l _ hx t).symm
  | cons e w ih =>
    obtain rfl := hw e (by simp)
    obtain ⟨t,ht⟩ := (cons_iff _).mp h
    have he : layer t x ⬝ᵥ layer t x = 1 := (layer_dot ..).trans hx
    exact ((radius_layer l _ hx t).symm.trans (radius_bc l _ he).symm).trans
      (ih ((cz_dot ..).trans he) (fun e h => hw e (by simp [h])) ht)

/-- The state just after the rotated AB step, with C deferred. -/
def initial (l : Line3) (x : Tensor3) (s t : ℝ) :=
  cz (l 0) (act (l 2) s (act (l 1) t x))

theorem initial_dot (l : Line3) (x : Tensor3) (s t : ℝ) :
    initial l x s t ⬝ᵥ initial l x s t = x ⬝ᵥ x := by rw [initial,cz_dot,act_dot,act_dot]

theorem first_ab (l : Line3) (x y : Tensor3) (w : List Edge3) :
    ryConverts (l 0 :: w) x y ↔ ∃ s t, ryConverts w (initial l x s t) y := by
  rw [cons_iff]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u (l 2),u (l 1),local_before ?_ h⟩
    rw [layer_order l]
    unfold initial act
    rw [bit_swap (l.injective.ne (by decide : (1:Fin 3) ≠ 0)),
      bit_swap (l.injective.ne (by decide : (2:Fin 3) ≠ 0)) (rot (u (l 2))) (rot (u (l 0))),
      ← commute_cz]
    exact ⟨_,single ..⟩
  · rintro ⟨s,t,h⟩
    obtain ⟨u,hu⟩ := layer_exists l s t 0
    exact ⟨u,by rw [hu,act_zero]; exact h⟩

theorem ab_conj (l : Line3) (x : Tensor3) :
    onBit (l 2) (spin 0) (cz (l 0) x) = cz (l 0) (onBit (l 2) (spin 0) x) ∧
    onBit (l 2) (spin 1) (cz (l 0) x) =
      cz (l 0) (onBit (l 2) (spin 1) (onBit (l 1) (spin 0) x)) := by
  constructor <;> apply read_inj l <;> simp only [read_bit,read_cz] <;>
    funext ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> simp [onBit,bitAt,spin,cz]

theorem initial_components (l : Line3) (x : Tensor3) (s t : ℝ) :
    marginal l (initial l x s t) 0 = marginal l x ⬝ᵥ axis s ∧
    marginal l (initial l x s t) 1 = (J *ᵥ axis s) ⬝ᵥ (joint l x *ᵥ axis t) := by
  unfold initial
  constructor
  · rw [show ∀ z, marginal l (cz (l 0) z) 0 = marginal l z 0 from fun z => by
      unfold marginal; rw [(ab_conj l z).1,cz_dot],marginal_rot,
      marginal_other l _ (l.injective.ne (by decide : (1:Fin 3) ≠ 2))]
    simp [axis,dotProduct]
    ring
  · have h := l.injective.ne (by decide : (1:Fin 3) ≠ 2)
    unfold marginal act
    rw [(ab_conj l _).2,cz_dot,bit_adjoint,bit_swap h,← bit_mul,← bit_mul,spin_rot,
      bit_adjoint,bit_swap h (rot t)ᵀ,← bit_mul,← bit_mul,spin_rot]
    simp only [bit_linear,bit_right,dotProduct_add,dotProduct_smul,smul_eq_mul]
    simp [mulVec,dotProduct,axis,J,joint]
    ring

theorem axis_unit (t : ℝ) : axis t ⬝ᵥ axis t = 1 := by
  simp [dotProduct,axis,← sq,cos_sq_add_sin_sq]

theorem initial_iff (l : Line3) (x y : Tensor3) (hx : x ⬝ᵥ x = 1) (s t : ℝ) :
    radius l (initial l x s t) = radius l y ↔ admissible l x y (axis s) (axis t) := by
  have he := radius_sq l _ ((initial_dot l x s t).trans hx)
  rw [(initial_components l x s t).1,(initial_components l x s t).2] at he
  simp only [admissible,axis_unit,true_and,← he]
  exact (sq_eq_sq₀ (radius_nonneg ..) (radius_nonneg ..)).symm

end
end ThreeGatesForRealThreeQubitConversion
