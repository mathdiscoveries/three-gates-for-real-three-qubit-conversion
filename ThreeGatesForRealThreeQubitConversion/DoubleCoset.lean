/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Central

/-! # The one-CZ double coset in the orthogonal group -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem KfixP (s t : ℝ) : conj4 (K s t) P = P :=
  (fixed_iff (K_orth ..) _).mpr (K_comm_P ..)
theorem KfixQ (s t : ℝ) : conj4 (K s t) Q = Q :=
  (fixed_iff (K_orth ..) _).mpr (K_comm_Q ..)

theorem KP (s t : ℝ) :
    conj4 (K s t * D) P = form (-1) 0 (cos (2*t)) (sin (2*t)) := by
  rw [show K s t = K 0 t * K s 0 by simp [K_add],conj_mul,conj_mul]
  have g : conj4 (K s 0) (conj4 D P) = conj4 D P := by
    apply (fixed_iff (K_orth ..) _).mpr
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [K,conj4,D,diag4,blocks,P,J,rot,spin,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [g]
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [K,conj4,D,diag4,blocks,P,J,form,rot,spin,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      cos_two_mul',sin_two_mul] <;> ring

theorem KQ (s t : ℝ) :
    conj4 (K s t * D) Q = form 1 (cos (2*s)) 0 (sin (2*s)) := by
  rw [show K s t = K s 0 * K 0 t by simp [K_add],conj_mul,conj_mul]
  have g : conj4 (K 0 t) (conj4 D Q) = conj4 D Q := by
    apply (fixed_iff (K_orth ..) _).mpr
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [K,conj4,D,diag4,blocks,Q,J,rot,spin,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [g]
  ext ⟨i,j⟩ ⟨k,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [K,conj4,D,diag4,blocks,Q,J,form,rot,spin,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      cos_two_mul',sin_two_mul] <;> ring

theorem ipP (x y z : ℝ) : ip4 P (form 1 x y z) = 4*y := by
  simp [ip4,P,J,form,blocks,trace,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  ring
theorem ipQ (x y z : ℝ) : ip4 Q (form (-1) x y z) = 4*x := by
  simp [ip4,Q,J,form,blocks,trace,mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  ring

/-- Matrices with exactly one CZ slot between two local layers. -/
def singleBC (M : Mat4) := ∃ a b c d, M = K a b * D * K c d

theorem single_props {M : Mat4} (h : singleBC M) : orth M ∧ M.det = -1 ∧ checkPair M = (0,0) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  refine ⟨((K_orth ..).mul D_orth).mul (K_orth ..),?_,?_⟩
  · rw [det_mul,det_mul,(K_oriented ..).2,(K_oriented ..).2,Ddet]; norm_num
  · rw [checkPair,conj_mul,KfixP,KP,ipQ,conj_mul,KfixQ,KQ,ipP,mul_zero]

theorem single_of_traces {M : Mat4} (h : orth M) (hd : M.det = -1) (hp : checkPair M = (0,0)) :
    singleBC M := by
  obtain ⟨x,y,z,hn,he⟩ := classify (conj_orth h P_props.1) (skew_conj P_props.2 M) (-1)
    (by norm_num) (by rw [pf_P,hd])
  obtain ⟨a,b,c,hm,hf⟩ := classify (conj_orth h Q_props.1) (skew_conj Q_props.2 M) 1
    (by norm_num) (by rw [pf_Q,hd])
  rw [checkPair,he,hf,ipQ,ipP,Prod.mk.injEq] at hp
  obtain rfl : x = 0 := by linarith
  obtain rfl : b = 0 := by linarith
  obtain ⟨s,hs,hs'⟩ := circle a c (by simpa using hm)
  obtain ⟨t,ht,ht'⟩ := circle y z (by simpa using hn)
  let L := K (s/2) (t/2) * D
  have hl : orth L := (K_orth ..).mul D_orth
  have eqP : conj4 M P = conj4 L P := by
    unfold L
    rw [he,KP,mul_div_cancel₀ _ (two_ne_zero' ℝ),ht,ht']
  have eqQ : conj4 M Q = conj4 L Q := by
    unfold L
    rw [hf,KQ,mul_div_cancel₀ _ (two_ne_zero' ℝ),hs,hs']
  obtain ⟨u,v,hk⟩ := centralizer (hl.transp.mul h)
    (by rw [conj_mul,eqP,conj_inv hl]) (by rw [conj_mul,eqQ,conj_inv hl])
  refine ⟨s/2,t/2,u,v,?_⟩
  change M = L * K u v
  rw [← hk,← Matrix.mul_assoc,hl.rev,Matrix.one_mul]

end
end ThreeGatesForRealThreeQubitConversion
