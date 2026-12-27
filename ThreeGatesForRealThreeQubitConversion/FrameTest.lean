/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Stabilizer

/-! # The frame criterion below spectator radius one -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem frame_transport (l : Line3) (x y : Tensor3) (H G : Mat4)
    (hr : radius l x = radius l y) (hx : frame l x H) (hy : frame l y G) :
    ryConverts [l 2] x y ↔ ∃ M u, singleBC M ∧
      M * H * model (radius l x) = G * model (radius l x) * rot u := by
  obtain ⟨_,s,hs⟩ := (frame_eq ..).mp hx
  obtain ⟨_,t,ht⟩ := (frame_eq ..).mp hy
  rw [← hr] at ht
  rw [one_matrix]
  simp only [Matrix.mul_assoc _ H,hs,ht]
  constructor
  · rintro ⟨M,v,h,g⟩
    refine ⟨M,v+s-t,h,?_⟩
    rw [← Matrix.mul_assoc,g,Matrix.mul_assoc,Matrix.mul_assoc,← rot_add,← rot_add]
    ring_nf
  · rintro ⟨M,v,h,g⟩
    refine ⟨M,t+v-s,h,?_⟩
    rw [← Matrix.mul_assoc] at g
    have he := congrArg (fun N : Rect => N * rot (-s)) g
    simp only [Matrix.mul_assoc,← rot_add,add_neg_cancel,rot_zero,Matrix.mul_one] at he
    convert he using 2

theorem single_neg {M : Mat4} (h : singleBC M) : singleBC (-M) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have e : K (a+π) b = -K a b := by
    ext ⟨i,j⟩ ⟨k,n⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
      simp [K,rot]
  exact ⟨a+π,b,c,d,by rw [e,Matrix.neg_mul,Matrix.neg_mul]⟩

theorem normalize_sign (r : ℝ) (hr : 0 ≤ r) (hl : r < 1) (N : Mat4) (hn : orth N)
    (u : ℝ) (he : N * model r = model r * rot u) :
    ∃ v, (r=0 ∨ v=0) ∧ ∃ M, (M=N ∨ M= -N) ∧ M * model r = model r * rot v := by
  rcases stabilizes r u hr hl hn he with h|h
  · exact ⟨u,Or.inl h,N,Or.inl rfl,he⟩
  have hc : cos u = 1 ∨ cos u = -1 := by
    have eq := sin_sq_add_cos_sq u
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_add] at eq
    exact sq_eq_one_iff.mp eq
  refine ⟨0,Or.inr rfl,?_⟩
  rcases hc with k|k
  · have hh : rot u = rot 0 := by simp [rot,h,k]
    exact ⟨N,Or.inl rfl,by rw [he,hh]⟩
  · have hh : rot u = -rot 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot,h,k]
    exact ⟨-N,Or.inr rfl,by rw [Matrix.neg_mul,he,hh,Matrix.mul_neg,neg_neg]⟩

theorem frame_iff (l : Line3) (x y : Tensor3) (H G : Mat4)
    (hr : radius l x = radius l y) (hl : radius l x < 1) (hx : frame l x H) (hy : frame l y G) :
    ryConverts [l 2] x y ↔ traceTest (radius l x) H G := by
  rw [frame_transport l x y H G hr hx hy]
  have ho : orth H := hx.1.1
  have go : orth G := hy.1.1
  have hd := hx.1.2
  have gd := hy.1.2
  constructor
  · rintro ⟨M,u,hM,he⟩
    let N := Gᵀ * M * H
    obtain ⟨hm,dm,_⟩ := single_props hM
    have hn : orth N := (go.transp.mul hm).mul ho
    have dn : N.det = -1 := by simp [N,det_mul,gd,hd,dm]
    have he' : N * model (radius l x) = model (radius l x) * rot u := by
      unfold N
      rw [Matrix.mul_assoc Gᵀ M H,Matrix.mul_assoc Gᵀ,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
        show Gᵀ*G=1 from go,Matrix.one_mul]
    have eq : G * N * Hᵀ = M := by
      unfold N
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,go.rev,Matrix.one_mul,Matrix.mul_assoc,
        ho.rev,Matrix.mul_one]
    obtain ⟨v,hv,L,hL,g⟩ := normalize_sign _ (radius_nonneg ..) hl N hn _ he'
    have p : orth L ∧ L.det = -1 ∧ singleBC (G * L * Hᵀ) := by
      rcases hL with rfl|rfl
      · exact ⟨hn,dn,eq.symm ▸ hM⟩
      · refine ⟨by simp [orth,show Nᵀ*N=1 from hn],?_,?_⟩
        · rw [det_neg,dn]; norm_num [Fintype.card_prod]
        · rw [Matrix.mul_neg,Matrix.neg_mul,eq]; exact single_neg hM
    obtain ⟨w,hw⟩ := block_result _ _ (radius_nonneg ..) hl p.1 p.2.1 g
    refine ⟨v,w,hv,?_⟩
    rw [traces_eq,transfer_eq,← hw]
    exact (single_props p.2.2).2.2
  · rintro ⟨u,v,h,ht⟩
    rw [traces_eq,transfer_eq] at ht
    obtain ⟨hw,dw⟩ := W_props u v
    refine ⟨_,u,single_of_traces ((go.mul hw).mul ho.transp) ?_ ht,?_⟩
    · simp [det_mul,dw,gd,hd]
    · rw [Matrix.mul_assoc (G * Wblock u v),show Hᵀ*H=1 from ho,Matrix.mul_one,
        Matrix.mul_assoc, Wblock,model_commute _ _ (h.imp_right (by intro e; simp [e])),
        Matrix.mul_assoc]

end
end ThreeGatesForRealThreeQubitConversion
