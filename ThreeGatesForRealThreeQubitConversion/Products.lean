/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Region

/-! # Factoring conditional product states and preparing them on the standard line -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Determinant of the outer-bit slice at a fixed middle bit. -/
def detB (x : Tensor3) (b : Fin 2) := x (0,b,0)*x (1,b,1)-x (0,b,1)*x (1,b,0)

/-- Entries of the first column of a planar rotation. -/
def direction (s : ℝ) (i : Fin 2) := if i=0 then cos s else sin s

theorem vector_direction (f : Vec2) :
    ∃ r s : ℝ, ∀ i, f i = r * direction s i := by
  obtain ⟨s,h,k⟩ := polar (f 0) (f 1)
  refine ⟨√(f 0 ^ 2 + f 1 ^ 2),s,?_⟩
  intro i
  fin_cases i
  · exact h.symm
  · exact k.symm

theorem factor_slice (x : Tensor3) (b : Fin 2) (h : detB x b = 0) :
    ∃ r s t : ℝ, ∀ i j, x (i,b,j) = r * direction s i * direction t j := by
  have aux : ∃ t : ℝ, ∃ v : Vec2, ∀ i j, x (i,b,j) = v i * direction t j := by
    obtain ⟨r,t,ht⟩ := vector_direction (fun j => x (0,b,j))
    by_cases hr : r = 0
    · obtain ⟨q,u,hu⟩ := vector_direction (fun j => x (1,b,j))
      refine ⟨u,![0,q],?_⟩
      intro i j
      fin_cases i
      · simpa [hr] using ht j
      · exact hu j
    · let a := x (1,b,0)
      let c := x (1,b,1)
      have eq : cos t*c-sin t*a=0 := by
        apply mul_left_cancel₀ hr
        rw [mul_zero]
        unfold detB at h
        rw [ht 0,ht 1] at h
        simp [direction] at h
        unfold a c
        linear_combination h
      refine ⟨t,![r,cos t*a+sin t*c],?_⟩
      intro i j
      fin_cases i
      · exact ht j
      · change (fun k => x (1,b,k)) j = (cos t*a+sin t*c) * direction t j
        fin_cases j
        · change a = _ * cos t
          linear_combination -a * sin_sq_add_cos_sq t - sin t * eq
        · change c = _ * sin t
          linear_combination -c * sin_sq_add_cos_sq t + cos t * eq
  obtain ⟨t,v,hv⟩ := aux
  obtain ⟨r,s,hs⟩ := vector_direction v
  exact ⟨r,s,t,fun i j => by rw [hv,hs]⟩

/-- Two conditional product slices with signed weights and two directions per slice. -/
def branchTensor (r s t : Vec2) : Tensor3 :=
  fun p => r p.2.1 * direction (s p.2.1) p.1 * direction (t p.2.1) p.2.2

theorem branch_norm (r s t : Vec2) :
    branchTensor r s t ⬝ᵥ branchTensor r s t = r 0 ^ 2 + r 1 ^ 2 := by
  have aux (b : Fin 2) :
      ∑ i, ∑ j, branchTensor r s t (i,b,j) * branchTensor r s t (i,b,j) = r b ^ 2 := by
    simp [branchTensor,direction]
    linear_combination (r b)^2 * (sin (s b)^2+cos (s b)^2) * sin_sq_add_cos_sq (t b) +
      (r b)^2 * sin_sq_add_cos_sq (s b)
  simp [dotProduct,Fintype.sum_prod_type]
  have h := aux 0
  have k := aux 1
  simp at h k
  linear_combination h+k

theorem cz_pair (u v w : ℝ) :
    cz 2 (cz 0 (layer ![w,v,u] ket000Real)) =
      branchTensor (direction v) ![u,-u] ![w,-w] := by
  funext ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [cz,layer,bitAt,onBit,rot,ket000Real,branchTensor,direction] <;> ring

theorem branch_rotate (r s t : Vec2) (u w : ℝ) :
    layer ![w,0,u] (branchTensor r s t) =
      branchTensor r (fun i => u+s i) (fun i => w+t i) := by
  funext ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [layer,bitAt,onBit,rot,branchTensor,direction,cos_add,sin_add] <;> ring

theorem branch_build (r s t : Vec2) (hr : r 0 ^ 2 + r 1 ^ 2 = 1) :
    ryConverts [0,2] ket000Real (branchTensor r s t) := by
  obtain ⟨v,hv,hv'⟩ := circle _ _ hr
  refine ⟨![(t 0-t 1)/2,v,(s 0-s 1)/2],0,![(t 0+t 1)/2,0,(s 0+s 1)/2],?_⟩
  rw [layer_zero,cz_pair,branch_rotate]
  congr 1
  · funext i; fin_cases i <;> simp [direction,hv,hv']
  · funext i; fin_cases i <;> simp <;> ring
  · funext i; fin_cases i <;> simp <;> ring

theorem prepare_slices (x : Tensor3) (hx : x ⬝ᵥ x = 1) (h : ∀ b, detB x b = 0) :
    ryConverts [0,2] ket000Real x := by
  choose r s t ht using fun b => factor_slice x b (h b)
  have he : x = branchTensor r s t := funext fun ⟨a,b,c⟩ => ht b a c
  rw [he] at hx ⊢
  exact branch_build r s t ((branch_norm ..).symm.trans hx)

theorem switches_sign (f : ℝ → ℝ) (hf : Continuous f) (h : f (π/2) = -f 0) :
    ∃ t, f t = 0 := by
  rcases le_total (f 0) 0 with k|k
  · exact intermediate_value_univ 0 (π/2) hf ⟨k,by linarith⟩
  · exact intermediate_value_univ (π/2) 0 hf ⟨by linarith,k⟩

/-- Sum of the two outer-bit slice determinants. -/
def pencil (x : Tensor3) := detB x 0 + detB x 1

theorem prepare_pencil (x : Tensor3) (hx : x ⬝ᵥ x = 1) (h : pencil x = 0) :
    ryConverts [0,2] ket000Real x := by
  obtain ⟨s,hs⟩ := switches_sign (fun t => detB (act 1 t x) 0)
    (by simp [detB,act,onBit,bitAt,rot]; fun_prop)
    (by simp [detB,act,onBit,bitAt,rot]; unfold pencil detB at h; linarith)
  have hz : pencil (act 1 s x) = 0 := by
    simp [pencil,detB,act,onBit,bitAt,rot]
    unfold pencil detB at h
    linear_combination (cos s ^ 2 + sin s ^ 2) * h
  refine local_after (prepare_slices _ ((act_dot ..).trans hx) ?_)
    (backwards (show ryConverts [] x (act 1 s x) from ⟨_,single ..⟩))
  unfold pencil at hz
  intro b
  fin_cases b
  · exact hs
  · rw [hs,zero_add] at hz; exact hz

theorem last_angle (x : Tensor3) (e : Edge3) :
    ∃ i t, pencil (cz e (act i t x)) = 0 := by
  refine ⟨if e = 1 then 2 else 1, switches_sign _ ?_ ?_⟩
  · fin_cases e <;> simp [pencil,detB,act,cz,onBit,bitAt,rot] <;> fun_prop
  · fin_cases e <;> simp [pencil,detB,act,cz,onBit,bitAt,rot] <;> ring

theorem prepare_standard (x : Tensor3) (hx : x ⬝ᵥ x = 1) (e : Edge3) :
    ryConverts [0,2,e] ket000Real x := by
  obtain ⟨i,t,ht⟩ := last_angle x e
  have h := prepare_pencil _ ((cz_dot ..).trans ((act_dot ..).trans hx)) ht
  exact join h (backwards (show ryConverts [e] x (cz e (act i t x)) from
    ⟨fun j => if j=i then t else 0,0,by rw [layer_zero,single]⟩))

end
end ThreeGatesForRealThreeQubitConversion
