/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Products
public import ThreeGatesForRealThreeQubitConversion.Affine

/-! # Recovering the local factor from the two commuting quarter turns -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem K_comm_P (s t : ℝ) : K s t * P = P * K s t := by
  have hj : rot s * J = J * rot s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,rot,mul_apply]
  rw [K,P,← mul_kronecker_mul,← mul_kronecker_mul,hj,Matrix.mul_one,Matrix.one_mul]
theorem K_comm_Q (s t : ℝ) : K s t * Q = Q * K s t := by
  have hj : rot t * J = J * rot t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,rot,mul_apply]
  rw [K,Q,← mul_kronecker_mul,← mul_kronecker_mul,hj,Matrix.mul_one,Matrix.one_mul]

theorem fixed_iff {M : Mat4} (h : orth M) (A : Mat4) :
    conj4 M A = A ↔ M*A = A*M := by
  constructor
  · intro e
    have g := congrArg (fun N => N*M) e
    change M*A*Mᵀ*M=A*M at g
    rwa [Matrix.mul_assoc (M*A),show Mᵀ*M=1 from h,Matrix.mul_one] at g
  · intro e
    rw [conj4,e,Matrix.mul_assoc,h.rev,Matrix.mul_one]

theorem comm_columns {M : Mat4} (p : M*P=P*M) (q : M*Q=Q*M) (r : Fin 2) :
    (∀ i, M i (1,r) = ∑ j, P i j * M j (0,r)) ∧
    (∀ i, M i (r,1) = ∑ j, Q i j * M j (r,0)) := by
  constructor <;> intro i
  · change _ = (P*M) i (0,r)
    rw [← p]
    fin_cases r <;> simp [mul_apply,P,J,Fintype.sum_prod_type,Matrix.one_apply]
  · change _ = (Q*M) i (r,0)
    rw [← q]
    fin_cases r <;> simp [mul_apply,Q,J,Fintype.sum_prod_type,Matrix.one_apply]

theorem comm_ext {M N : Mat4} (p : M*P=P*M) (q : M*Q=Q*M)
    (a : N*P=P*N) (b : N*Q=Q*N) (h : ∀ i, M i aa = N i aa) : M=N := by
  have h1 (i : PairBit) : M i ab = N i ab := by
    rw [(comm_columns p q 0).2 i,(comm_columns a b 0).2 i]
    simp only [aa] at *
    simp only [h]
  ext i ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> norm_num
  · exact h i
  · exact h1 i
  · rw [(comm_columns p q 0).1,(comm_columns a b 0).1]
    simp only [aa] at h
    simp only [h]
  · rw [(comm_columns p q 1).1,(comm_columns a b 1).1]
    simp only [ab] at h1
    simp only [h1]

theorem fixed_column {M : Mat4} (h : orth M) (p : M*P=P*M) (q : M*Q=Q*M) :
    M aa aa*M bb aa - M ab aa*M ba aa = 0 := by
  have a (i : PairBit) : M i bb = ∑ j, P i j * (∑ k, Q j k * M k aa) := by
    rw [(comm_columns p q 1).1]
    simp only [(comm_columns p q 0).2]
  have he := congrArg (fun A : Mat4 => A aa bb) (show Mᵀ*M=1 from h)
  simp only [mul_apply,transpose_apply,a] at he
  simp [aa,bb,P,Q,J,Fintype.sum_prod_type,Matrix.one_apply] at he
  unfold aa bb ab ba
  linear_combination he / 2

theorem centralizer {M : Mat4} (h : orth M) (p : conj4 M P=P) (q : conj4 M Q=Q) :
    ∃ s t, M = K s t := by
  have hp := (fixed_iff h P).mp p
  have hq := (fixed_iff h Q).mp q
  let x : Tensor3 := fun i => M (i.1,i.2.2) aa
  obtain ⟨r,s,t,ht⟩ := factor_slice x 0 (fixed_column h hp hq)
  have hn := congrArg (fun A : Mat4 => A aa aa) (show Mᵀ*M=1 from h)
  have he (i j : Fin 2) : M (i,j) aa = r * direction s i * direction t j := ht i j
  simp [mul_apply,Fintype.sum_prod_type,he,direction] at hn
  have hr : r^2=1 := by
    linear_combination hn - r^2 * (sin s ^ 2 + cos s ^ 2) * sin_sq_add_cos_sq t -
      r^2 * sin_sq_add_cos_sq s
  obtain ⟨u,hu,hu'⟩ := circle (r*cos s) (r*sin s) (by
    rw [mul_pow,mul_pow,hr,one_mul,one_mul,cos_sq_add_sin_sq])
  refine ⟨u,t,comm_ext hp hq (K_comm_P ..) (K_comm_Q ..) ?_⟩
  rintro ⟨i,j⟩
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [K,aa,rot,direction,hu,hu']

end
end ThreeGatesForRealThreeQubitConversion
