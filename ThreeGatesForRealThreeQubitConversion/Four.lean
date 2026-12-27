/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Matching
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Two-qubit matrices in binary order -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open scoped Kronecker

/-- Two-bit row or column index in binary order. -/
abbrev PairBit := Fin 2 × Fin 2
/-- Binary index 00. -/
abbrev aa : PairBit := (0,0)
/-- Binary index 01. -/
abbrev ab : PairBit := (0,1)
/-- Binary index 10. -/
abbrev ba : PairBit := (1,0)
/-- Binary index 11. -/
abbrev bb : PairBit := (1,1)

/-- Assemble four two-by-two blocks in row order. -/
def blocks (A B C D : Mat2) : Mat4 := Matrix.of fun i j =>
  if i.1=0 then (if j.1=0 then A else B) i.2 j.2
  else (if j.1=0 then C else D) i.2 j.2

/-- Block diagonal with two successive two-by-two blocks. -/
def diag4 (A B : Mat2) := blocks A 0 0 B

/-- A local pair of rotations in BC order. -/
def K (s t : ℝ) : Mat4 := rot s ⊗ₖ rot t
/-- Controlled Z on the two-qubit register. -/
def D : Mat4 := diag4 1 (spin 0)
/-- Quarter turn on the first factor of the two-qubit register. -/
def P : Mat4 := J ⊗ₖ (1:Mat2)
/-- Quarter turn on the second factor of the two-qubit register. -/
def Q : Mat4 := (1:Mat2) ⊗ₖ J

theorem det4 (M : Mat4) : M.det =
  M aa aa * (!![M ab ab,M ab ba,M ab bb;M ba ab,M ba ba,M ba bb;M bb ab,M bb ba,M bb bb]).det -
  M aa ab * (!![M ab aa,M ab ba,M ab bb;M ba aa,M ba ba,M ba bb;M bb aa,M bb ba,M bb bb]).det +
  M aa ba * (!![M ab aa,M ab ab,M ab bb;M ba aa,M ba ab,M ba bb;M bb aa,M bb ab,M bb bb]).det -
  M aa bb * (!![M ab aa,M ab ab,M ab ba;M ba aa,M ba ab,M ba ba;M bb aa,M bb ab,M bb ba]).det := by
  let e : PairBit ≃ Fin 4 := finProdFinEquiv
  rw [← det_reindex_self e M,det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_mul,show (-1:ℝ)^(0+1) = -1 by norm_num,neg_mul,
    show (-1:ℝ)^2=1 by norm_num,show (-1:ℝ)^3= -1 by norm_num]
  rw [← add_assoc,← add_assoc,← sub_eq_add_neg,← sub_eq_add_neg]
  simp only [det_fin_three]
  rfl

theorem diag_det (A B : Mat2) : (diag4 A B).det = A.det * B.det := by
  rw [det4]
  simp [det_fin_three,diag4,blocks,aa,ab,ba,bb,det_fin_two]
  ring

theorem diag_mul (A B C E : Mat2) : diag4 A B * diag4 C E = diag4 (A*C) (B*E) := by
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [mul_apply,diag4,blocks,Fintype.sum_prod_type]

theorem diag_T (A B : Mat2) : (diag4 A B)ᵀ = diag4 Aᵀ Bᵀ := by
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [diag4,blocks]

theorem diag_one : diag4 1 1 = 1 := by
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [diag4,blocks]

theorem K_add (a b c d : ℝ) : K a b * K c d = K (a+c) (b+d) := by
  simp only [K,← mul_kronecker_mul,rot_add]
theorem K_T (s t : ℝ) : (K s t)ᵀ = K (-s) (-t) := by
  rw [K,K,← rot_T,← rot_T]
  rfl
@[simp] theorem K_zero : K 0 0 = 1 := by rw [K,rot_zero,one_kronecker_one]
theorem rot_det (t : ℝ) : (rot t).det = 1 := by
  simp [rot,← sq,cos_sq_add_sin_sq]
theorem K_oriented (s t : ℝ) : oriented (K s t) := by
  constructor
  · rw [K_T,K_add]; simp
  · rw [K,det_kronecker,rot_det,rot_det]; simp

@[simp] theorem DT : Dᵀ = D := by rw [D,diag_T,transpose_one]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [spin]
@[simp] theorem DD : D*D = 1 := by
  have h : spin 0 * spin 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spin,mul_apply]
  rw [D,diag_mul,h,Matrix.one_mul,diag_one]

@[simp] theorem Ddet : D.det = -1 := by simp [D,diag_det,spin]

/-- Orthonormal columns without an orientation restriction. -/
def orth (M : Mat4) : Prop := Mᵀ * M = 1
theorem orth.rev {M : Mat4} (h : orth M) : M * Mᵀ = 1 := mul_eq_one_comm.mp h
theorem orth.transp {M : Mat4} (h : orth M) : orth Mᵀ := by rw [orth,transpose_transpose,h.rev]
theorem orth.mul {M N : Mat4} (h : orth M) (k : orth N) : orth (M*N) := by
  rw [orth,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ,show Mᵀ*M=1 from h,Matrix.one_mul]
  exact k

theorem K_orth (s t : ℝ) : orth (K s t) := (K_oriented s t).1
theorem D_orth : orth D := by rw [orth,DT,DD]

/-- Matrix congruence by U, equal to conjugation when U is orthogonal. -/
def conj4 (U A : Mat4) := U * A * Uᵀ
theorem conj_mul (U V A : Mat4) : conj4 (U*V) A = conj4 U (conj4 V A) := by
  simp only [conj4,transpose_mul,Matrix.mul_assoc]
theorem conj_orth {U A : Mat4} (h : orth U) (g : orth A) : orth (conj4 U A) :=
  (h.mul g).mul h.transp
theorem conj_inv {U : Mat4} (h : orth U) (A : Mat4) : conj4 Uᵀ (conj4 U A) = A := by
  rw [← conj_mul,show Uᵀ*U=1 from h]; simp [conj4]

end
end ThreeGatesForRealThreeQubitConversion
