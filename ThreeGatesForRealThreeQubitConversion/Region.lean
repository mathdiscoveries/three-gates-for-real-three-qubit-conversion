/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Sharp

/-! # The open region of cost three -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem replay {w : List Edge3} {x y : Tensor3} (h : ryConverts w x y) (a : Tensor3) :
    ∃ b, ryConverts w a b ∧ x ⬝ᵥ a = y ⬝ᵥ b ∧ a ⬝ᵥ a = b ⬝ᵥ b := by
  induction w generalizing x a with
  | nil =>
    obtain ⟨t,rfl⟩ := h
    exact ⟨_,⟨t,rfl⟩,(layer_dot ..).symm,(layer_dot ..).symm⟩
  | cons e w ih =>
    obtain ⟨t,ht⟩ := (cons_iff e).mp h
    obtain ⟨b,hb,g,k⟩ := ih ht (cz e (layer t a))
    rw [cz_dot,layer_dot] at g k
    exact ⟨b,(cons_iff _).mpr ⟨t,hb⟩,g,k⟩

theorem sep_dot (x y : Tensor3) :
    separation x y = √(x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y) := by
  unfold separation dotProduct
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sep_symm (x y : Tensor3) : separation x y = separation y x := by
  rw [sep_dot,sep_dot,dotProduct_comm x y]
  congr 1
  ring

/-- The real product of two quarter turns before inserting the minus sign of YY. -/
def yyOp (e : Edge3) (x : Tensor3) := onBit (e+1) J (onBit (e+2) J x)

theorem yyOp_dot (e : Edge3) (x y : Tensor3) : yyOp e x ⬝ᵥ yyOp e y = x ⬝ᵥ y := by
  have hj : Jᵀ * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,mul_apply]
  unfold yyOp
  rw [bit_adjoint,← bit_mul,hj,bit_one,bit_adjoint,← bit_mul,hj,bit_one]

theorem dot_bound (x y z : Tensor3) (h : z ⬝ᵥ z = 1) :
    x ⬝ᵥ z - y ⬝ᵥ z ≤ separation x y := by
  have H := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (x-y) z
  rw [← sub_dotProduct]
  have hz : (∑ i, z i ^ 2) = 1 := by simpa [sq,dotProduct] using h
  rw [hz,sqrt_one,mul_one] at H
  exact H

theorem yy_bound (e : Edge3) (x y : Tensor3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    yy e x - yy e y ≤ 2 * separation x y := by
  have h := dot_bound y x (yyOp e x) ((yyOp_dot ..).trans hx)
  have k := dot_bound (yyOp e y) (yyOp e x) y hy
  rw [sep_dot,yyOp_dot,yyOp_dot,yyOp_dot,← sep_dot,sep_symm] at k
  rw [sep_symm] at h
  rw [dotProduct_comm (yyOp e y),dotProduct_comm (yyOp e x)] at k
  change -(x ⬝ᵥ yyOp e x) - -(y ⬝ᵥ yyOp e y) ≤ _
  linarith

theorem ket_unit : ∑ b, ket000Real b ^ 2 = 1 := by
  norm_num [ket000Real,Fintype.sum_prod_type]
theorem w_unit : ∑ b, wStateReal b ^ 2 = 1 := by
  norm_num [wStateReal,Fintype.sum_prod_type,div_pow,Real.sq_sqrt]

/-- The strict sum metric ball of radius one third about 000,W has cost three. -/
theorem distance_three_region :
    (∑ b, ket000Real b ^ 2) = 1 ∧ (∑ b, wStateReal b ^ 2) = 1 ∧
    ∀ x y : RealUnit3, separation x ket000Real + separation y wStateReal < 1 / 3 →
      costIs x y 3 := by
  refine ⟨ket_unit,w_unit,?_⟩
  intro x y h
  obtain ⟨w,hw,_,g⟩ := upper (Equiv.refl _) x y
  refine ⟨⟨w,hw,g⟩,?_⟩
  intro v hv
  by_contra! hlen
  obtain ⟨z,hz,h1,h2⟩ := replay hv ket000Real
  obtain ⟨e,he⟩ := zero_short (by omega) hz
  have hn : z ⬝ᵥ z = 1 := h2.symm.trans (unit_dot ⟨_,ket_unit⟩)
  have hd : separation x ket000Real = separation y z := by
    rw [sep_dot,sep_dot,h1,h2,unit_dot,unit_dot]
  have a := yy_bound e wStateReal y (unit_dot ⟨_,w_unit⟩) (unit_dot y)
  have b := yy_bound e y z (unit_dot y) hn
  rw [w_yy,sep_symm] at a
  linarith

end
end ThreeGatesForRealThreeQubitConversion
