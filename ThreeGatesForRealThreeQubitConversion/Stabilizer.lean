/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Slices

/-! # Stabilizer of the ordered singular values and the complementary reflection -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem rot_orth (t : ℝ) : (rot t)ᵀ * rot t = 1 := by
  rw [rot_T,← rot_add,neg_add_cancel,rot_zero]

theorem W_props (u v : ℝ) : orth (Wblock u v) ∧ (Wblock u v).det = -1 := by
  have h : (spin 0)ᵀ * spin 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spin,mul_apply]
  constructor
  · rw [orth,Wblock,diag_T,diag_mul,rot_orth,transpose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (rot v)ᵀ,rot_orth,Matrix.one_mul,h,diag_one]
  · rw [Wblock,diag_det,det_mul,rot_det,rot_det]; simp [spin]

theorem complement (A : Mat2) (ha : Aᵀ*A=1) (hd : A.det = -1) :
    ∃ v, A = rot v * spin 0 := by
  have hn := congrArg (fun B : Mat2 => B 0 0) ha
  have ho := congrArg (fun B : Mat2 => B 0 1) ha
  simp [mul_apply,← sq] at hn ho
  rw [det_fin_two] at hd
  obtain ⟨v,hc,hs⟩ := circle _ _ hn
  have e : A 0 1 = A 1 0 := by
    linear_combination A 0 0 * ho - A 1 0 * hd - A 0 1 * hn
  have f : A 1 1 = -A 0 0 := by
    linear_combination A 1 0 * ho + A 0 0 * hd - A 1 1 * hn
  refine ⟨v,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,spin,mul_apply,hc,hs,e,f]

theorem finish_block {M : Mat4} (h : orth M) (hd : M.det = -1) (u : ℝ)
    (he : ∀ i j, M i (0,j) = if i.1=0 then rot u i.2 j else 0) :
    ∃ v, M = Wblock u v := by
  let A : Mat2 := Matrix.of fun i j => M (1,i) (1,j)
  have ht (i j : Fin 2) : M (0,i) (1,j) = 0 := by
    have g := congrArg (fun N : Mat4 => N (0,i) (0,i)) h.rev
    have eq : M (0,i) (1,0)^2 + M (0,i) (1,1)^2 = 0 := by
      simp [mul_apply,Fintype.sum_prod_type,he,← sq] at g
      fin_cases i <;> simp [rot] at g ⊢ <;> linarith [sin_sq_add_cos_sq u]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),sq_eq_zero_iff,sq_eq_zero_iff] at eq
    fin_cases j
    · exact eq.1
    · exact eq.2
  have heq : M = diag4 (rot u) A := by
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [diag4,blocks,A,ht,he]
  rw [heq,diag_det,rot_det,one_mul] at hd
  have ha : Aᵀ*A=1 := by
    have g : Mᵀ*M=1 := h
    rw [heq,diag_T,diag_mul] at g
    ext i j
    simpa [diag4,blocks,Matrix.one_apply] using congrArg (fun N : Mat4 => N (1,i) (1,j)) g
  obtain ⟨v,hv⟩ := complement A ha hd
  exact ⟨v,by rw [heq,hv];rfl⟩

theorem model_commute (r u : ℝ) (h : r=0 ∨ sin u=0) (B : Mat2) :
    diag4 (rot u) B * model r = model r * rot u := by
  ext ⟨i,j⟩ k
  rw [model_mul]
  rcases h with h|h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [diag4,blocks,model,mul_apply,rot,h,len,mul_comm]

theorem stabilizes (r u : ℝ) (hr : 0 ≤ r) (hr' : r < 1) {M : Mat4} (h : orth M)
    (he : M * model r = model r * rot u) : r=0 ∨ sin u=0 := by
  have g := congrArg (fun N : Rect => Nᵀ*N) he
  have hm : Mᵀ*M = 1 := h
  simp only [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ M,hm,Matrix.one_mul] at g
  have eq := congrArg (fun A : Mat2 => A 0 0) g
  simp [mul_apply,model,rot] at eq
  have h0 : len r 0 ^ 2 = (1+r)/2 := sq_sqrt (by positivity : 0 ≤ (1+r)/2)
  have h1 : len r 1 ^ 2 = (1 + -r)/2 := sq_sqrt (by linarith : 0 ≤ (1 + -r)/2)
  have e : r * sin u ^ 2 = 0 := by
    linear_combination eq + len r 0 ^ 2 * sin_sq_add_cos_sq u +
      sin u ^ 2 * (h1-h0)
  simpa using e

theorem block_result (r u : ℝ) (hr : 0 ≤ r) (hr' : r < 1) {M : Mat4} (h : orth M)
    (hd : M.det = -1) (he : M * model r = model r * rot u) : ∃ v, M = Wblock u v := by
  have g := stabilizes r u hr hr' h he
  rw [← model_commute r u g 1] at he
  apply finish_block h hd
  intro i j
  have hp : 0 < len r j := by
    unfold len
    apply sqrt_pos_of_pos
    split <;> linarith
  have eq := congrArg (fun N : Rect => N i j) he
  simp only [model_mul] at eq
  rw [mul_right_cancel₀ hp.ne' eq]
  rcases i with ⟨i,k⟩
  fin_cases i <;> simp [diag4,blocks]

end
end ThreeGatesForRealThreeQubitConversion
