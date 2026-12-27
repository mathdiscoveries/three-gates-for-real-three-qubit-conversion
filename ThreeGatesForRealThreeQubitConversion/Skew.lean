/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Four

/-! # The two families of orthogonal complex structures in four dimensions -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Pfaffian formula in binary index order for skew matrices. -/
def pf (M : Mat4) := M ab aa * M bb ba - M ba aa * M bb ab + M bb aa * M ba ab

theorem pf_P (U : Mat4) : pf (conj4 U P) = -U.det := by
  rw [det4]
  simp [pf,conj4,P,J,aa,ab,ba,bb,det_fin_three,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  ring

theorem pf_Q (U : Mat4) : pf (conj4 U Q) = U.det := by
  rw [det4]
  simp [pf,conj4,Q,J,aa,ab,ba,bb,det_fin_three,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  ring

/-- Skew symmetry over the reals. -/
def skew (M : Mat4) := Mᵀ = -M

theorem P_props : orth P ∧ skew P := by
  constructor
  · unfold orth
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [mul_apply,Fintype.sum_prod_type,P,J,Matrix.one_apply]
  · unfold skew
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [P,J]

theorem Q_props : orth Q ∧ skew Q := by
  constructor
  · unfold orth
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [mul_apply,Fintype.sum_prod_type,Q,J,Matrix.one_apply]
  · unfold skew
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [Q,J]

theorem skew_conj {A : Mat4} (h : skew A) (U : Mat4) : skew (conj4 U A) := by
  simp only [skew,conj4,transpose_mul,transpose_transpose,show Aᵀ = -A from h,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

/-- Skew matrix in the P family for d = 1 or the Q family for d = −1. -/
def form (d x y z : ℝ) : Mat4 :=
  blocks !![0,-x;x,0] !![-y,-z;d*z,-d*y] !![y,-d*z;z,d*y] !![0,d*x;-d*x,0]

/-- The Pfaffian distinguishes the two triples. Equalities in the sum of
squares force all entries from the first column. -/
theorem classify {M : Mat4} (hm : orth M) (hs : skew M) (d : ℝ) (hd : d^2=1)
    (hp : pf M = -d) :
    ∃ x y z, x^2+y^2+z^2=1 ∧ M = form d x y z := by
  have sk (i j : PairBit) : M i j = -M j i := congrArg (fun A : Mat4 => A j i) hs
  have diag (i : PairBit) : M i i = 0 := by linarith [sk i i]
  have col (i : PairBit) : M aa i ^2 + M ab i ^2 + M ba i ^2 + M bb i ^2 = 1 := by
    have h := congrArg (fun A : Mat4 => A i i) (show Mᵀ*M = 1 from hm)
    simp [mul_apply,Fintype.sum_prod_type] at h
    unfold aa ab ba bb
    linear_combination h
  have h0 := col aa
  have h1 := col ab
  have h2 := col ba
  have h3 := col bb
  rw [diag] at h0
  rw [diag,sk aa ab] at h1
  rw [diag,sk aa ba,sk ab ba] at h2
  rw [diag,sk aa bb,sk ab bb,sk ba bb] at h3
  unfold pf at hp
  have eq : (M bb ba + d*M ab aa)^2 + (M bb ab - d*M ba aa)^2 +
      (M ba ab + d*M bb aa)^2 = 0 := by
    linear_combination (h0+h1+h2+h3)/2 + 2*d*hp +
      (M ab aa^2 + M ba aa^2 + M bb aa^2 - 2)*hd
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),sq_eq_zero_iff,sq_eq_zero_iff,
    sq_eq_zero_iff] at eq
  have eq1 : M bb ba = -d*M ab aa := by linarith [eq.1.1]
  have eq2 : M bb ab = d*M ba aa := by linarith [eq.1.2]
  have eq3 : M ba ab = -d*M bb aa := by linarith [eq.2]
  refine ⟨M ab aa,M ba aa,M bb aa,by linarith,?_⟩
  have h := sk aa ab
  have g := sk aa ba
  have k := sk aa bb
  have u := sk ab ba
  have v := sk ab bb
  have w := sk ba bb
  simp only [aa,ab,ba,bb] at *
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [form,blocks,diag,h,g,k,u,v,w,eq1,eq2,eq3]

end
end ThreeGatesForRealThreeQubitConversion
