/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.FrameTest

/-! # Signed two-qubit diagonal forms and the rank-one case -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

/-- Diagonal two-qubit form in the first column with second column zero. -/
def pairForm (h : ℝ) : Rect := Matrix.of fun i j =>
  if j=0 then (if i=aa then cos h else if i=bb then sin h else 0) else 0

theorem signed_angles (a b c d : ℝ) (hn : a^2+b^2+c^2+d^2=1) :
    ∃ s t h, cos s*cos t*cos h + sin s*sin t*sin h = a ∧
      cos s*sin t*cos h - sin s*cos t*sin h = b ∧
      sin s*cos t*cos h - cos s*sin t*sin h = c ∧
      sin s*sin t*cos h + cos s*cos t*sin h = d := by
  let p := √((a+d)^2+(c-b)^2)
  let q := √((a-d)^2+(c+b)^2)
  have hp : p^2 = (a+d)^2+(c-b)^2 := sq_sqrt (by positivity)
  have hq : q^2 = (a-d)^2+(c+b)^2 := sq_sqrt (by positivity)
  obtain ⟨h,hc,hs⟩ := circle ((p+q)/2) ((p-q)/2) (by linear_combination hn + (hp+hq)/2)
  obtain ⟨u,hu,hu'⟩ := polar (a+d) (c-b)
  obtain ⟨v,hv,hv'⟩ := polar (a-d) (c+b)
  let s := (v+u)/2
  let t := (v-u)/2
  have eu : s-t=u := by unfold s t; ring
  have ev : s+t=v := by unfold s t; ring
  rw [← eu,cos_sub] at hu
  rw [← eu,sin_sub] at hu'
  rw [← ev,cos_add] at hv
  rw [← ev,sin_add] at hv'
  refine ⟨s,t,h,?_⟩
  rw [hc,hs]
  unfold p q
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (hu+hv)/2
  · linear_combination (hv'-hu')/2
  · linear_combination (hv'+hu')/2
  · linear_combination (hu-hv)/2

theorem pair_normal (M : Mat4) (h : orth M) :
    ∃ s t u, M * model 1 = K s t * pairForm u := by
  have g := congrArg (fun N : Mat4 => N aa aa) (show Mᵀ*M=1 from h)
  simp [mul_apply,Fintype.sum_prod_type,← sq] at g
  rw [← add_assoc] at g
  obtain ⟨s,t,u,h1,h2,h3,h4⟩ := signed_angles _ _ _ _ g
  refine ⟨s,t,u,?_⟩
  have l0 : len 1 0 = 1 := by norm_num [len]
  have l1 : len 1 1 = 0 := by norm_num [len]
  ext ⟨i,j⟩ k
  rw [model_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [mul_apply,Fintype.sum_prod_type,pairForm,K,rot,l0,l1,aa,bb] <;>
    first | linear_combination -h1 | linear_combination -h2 |
      linear_combination -h3 | linear_combination -h4

theorem cnot_action (v : ℝ) (hv : cos v = sin v) (x : Rect) :
    K 0 v * (D * (K 0 (-v) * x)) = Matrix.of (fun i j =>
      if i.1=0 then x i j else x (1,1-i.2) j) := by
  have hs : sin v ^ 2 = 1/2 := by have e := sin_sq_add_cos_sq v; rw [hv] at e; linarith
  ext ⟨i,j⟩ k
  fin_cases i <;> fin_cases j <;>
    simp [K,D,diag4,blocks,spin,rot,mul_apply,Fintype.sum_prod_type,hv] <;>
    ring_nf <;> rw [hs] <;> ring

theorem pair_transfer (u w : ℝ) :
    ∃ M, singleBC M ∧ M * pairForm u = pairForm w := by
  obtain ⟨v,hv,hw⟩ := circle (√(1/2)) (√(1/2)) (by rw [sq_sqrt (by norm_num)]; norm_num)
  refine ⟨K (-u) v * D * K w (-v),⟨_,_,_,_,rfl⟩,?_⟩
  have h : K 0 v * (D * (K 0 (-v) * (K w 0 * pairForm u))) = K u 0 * pairForm w := by
    rw [cnot_action _ (hv.trans hw.symm)]
    ext ⟨i,j⟩ k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [K,rot,mul_apply,pairForm,Fintype.sum_prod_type,aa,bb] <;> ring
  have e := congrArg (fun A : Rect => K (-u) 0 * A) h
  simp only [← Matrix.mul_assoc,K_add,zero_add,add_zero,neg_add_cancel,K_zero,Matrix.one_mul] at e
  exact e

theorem single_K {M : Mat4} (h : singleBC M) (a b c d : ℝ) :
    singleBC (K a b * M * (K c d)ᵀ) := by
  obtain ⟨s,t,u,v,rfl⟩ := h
  exact ⟨a+s,b+t,u+ -c,v+ -d,by rw [K_T,← K_add,← K_add];simp only [Matrix.mul_assoc]⟩

theorem rank_one (l : Line3) (x y : Tensor3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : radius l x = radius l y) (hp : radius l x = 1) : ryConverts [l 2] x y := by
  obtain ⟨H,hH⟩ := frame_exists l x hx
  obtain ⟨G,hG⟩ := frame_exists l y hy
  rw [frame_transport l x y H G h hH hG,hp]
  obtain ⟨a,b,u,hu⟩ := pair_normal H hH.1.1
  obtain ⟨c,d,v,hv⟩ := pair_normal G hG.1.1
  obtain ⟨M,hM,e⟩ := pair_transfer u v
  refine ⟨_,0,single_K hM c d a b,?_⟩
  rw [rot_zero,Matrix.mul_one,hv,Matrix.mul_assoc _ H,hu,
    Matrix.mul_assoc _ (K a b)ᵀ,← Matrix.mul_assoc (K a b)ᵀ,(K_oriented ..).1,
    Matrix.one_mul,Matrix.mul_assoc,e]

end
end ThreeGatesForRealThreeQubitConversion
