/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Gates
public import Mathlib.Algebra.Quaternion

/-! # Two-sided quaternion multiplication on the BC columns -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Quaternion
/-- Real quaternions used to encode BC columns. -/
abbrev Q4 := ℍ[ℝ]

/-- Unit quaternion on the real and i coordinate plane. -/
def qi (t : ℝ) : Q4 := ⟨cos t,sin t,0,0⟩
/-- Unit quaternion on the real and j coordinate plane. -/
def qj (t : ℝ) : Q4 := ⟨cos t,0,sin t,0⟩

theorem eulerI (p : Q4) (h : normSq p = 1) :
    ∃ a b c, qi a * qj b * qi c = p := by
  obtain ⟨u,hu,hv⟩ := polar p.re p.imI
  obtain ⟨v,hw,hz⟩ := polar p.imJ p.imK
  obtain ⟨b,hb,hc⟩ := circle (√(p.re^2+p.imI^2)) (√(p.imJ^2+p.imK^2)) (by
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity),← add_assoc]
    exact (normSq_def' p).symm.trans h)
  let a := (u+v)/2
  let c := (u-v)/2
  have h1 : a+c=u := by unfold a c; ring
  have h2 : a-c=v := by unfold a c; ring
  refine ⟨a,b,c,?_⟩
  rw [← h1] at hu hv
  rw [← h2] at hw hz
  apply Quaternion.ext <;> simp [qi,qj,hb,hc] <;>
    simp only [cos_add,sin_add,cos_sub,sin_sub] at hu hv hw hz
  · linear_combination hu
  · linear_combination hv
  · linear_combination hw
  · linear_combination hz

/-- Swap the two generators i and j and negate their product k. -/
def exchange (p : Q4) : Q4 := ⟨p.re,p.imJ,p.imI,-p.imK⟩

theorem exchange_mul (p q : Q4) : exchange (p*q) = exchange p * exchange q := by
  apply Quaternion.ext <;> simp [exchange] <;> ring

theorem eulerJ (p : Q4) (h : normSq p = 1) :
    ∃ a b c, qj a * qi b * qj c = p := by
  obtain ⟨a,b,c,he⟩ := eulerI (exchange p) (by
    simp [normSq_def',exchange] at h ⊢; linarith)
  have g := congrArg exchange he
  rw [exchange_mul,exchange_mul] at g
  refine ⟨a,b,c,?_⟩
  simpa [exchange,qi,qj] using g

/-- Conjugacy of imaginary quaternions of the same length, including antipodes. -/
theorem intertwine (p q : Q4) (hp : p.re=0) (hq : q.re=0) (h : normSq p = normSq q) :
    ∃ u : Q4, normSq u = 1 ∧ u*p = q*u := by
  have hu : ∃ u : Q4, u ≠ 0 ∧ u*p = q*u := by
    by_cases hs : q+p = 0
    · have eq := eq_neg_of_add_eq_zero_left hs
      subst q
      by_cases hz : p.imI=0 ∧ p.imJ=0
      · refine ⟨⟨0,1,0,0⟩,fun e => one_ne_zero (congrArg (fun r : Q4 => r.imI) e),?_⟩
        apply Quaternion.ext <;> simp [hp,hz.1,hz.2]
      · refine ⟨⟨0,-p.imJ,p.imI,0⟩,?_,?_⟩
        · intro he
          exact hz ⟨congrArg (fun r : Q4 => r.imJ) he,neg_eq_zero.mp (congrArg (fun r : Q4 => r.imI) he)⟩
        · apply Quaternion.ext <;> simp [hp] <;> ring
    · refine ⟨q+p,hs,?_⟩
      have a := star_mul_self p
      have b := star_mul_self q
      rw [star_eq_neg.mpr hp,neg_mul,h] at a
      rw [star_eq_neg.mpr hq,neg_mul] at b
      rw [add_mul,mul_add,neg_injective (a.trans b.symm),add_comm]
  obtain ⟨u,hu,he⟩ := hu
  have pos : 0 < normSq u := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hu).symm
  refine ⟨(√(normSq u))⁻¹ • u,?_,?_⟩
  · rw [normSq_smul,inv_pow,sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  · rw [smul_mul_assoc,mul_smul_comm,he]

theorem matchPair (p q a b : Q4) (hp : normSq p ≠ 0)
    (hn : normSq p = normSq a) (hm : normSq q = normSq b)
    (ho : (q * star p).re = 0) (hg : (b * star a).re = 0) :
    ∃ u v : Q4, normSq u = 1 ∧ normSq v = 1 ∧ u*p*v = a ∧ u*q*v = b := by
  obtain ⟨u,hu,he⟩ := intertwine _ _ ho hg (by simp [hn,hm])
  have hne : u*p ≠ 0 := normSq_ne_zero.mp (by rw [map_mul,hu,one_mul]; exact hp)
  refine ⟨u,(u*p)⁻¹*a,hu,?_,mul_inv_cancel_left₀ hne _,?_⟩
  · rw [map_mul,map_inv₀,map_mul,hu,one_mul,← hn,inv_mul_cancel₀ hp]
  have H : u*q * star (u*p) = b * star a := by
    rw [star_mul,← mul_assoc, mul_assoc u q,he,mul_assoc (b * star a),self_mul_star,hu]
    simp
  have H' := congrArg (fun t => t * (u*p)) H
  rw [mul_assoc (u*q),star_mul_self,map_mul,hu,one_mul] at H'

  apply mul_right_cancel₀ (show (↑(normSq p) : Q4) ≠ 0 from fun e =>
    hp (congrArg (fun r : Q4 => r.re) e))
  rw [mul_assoc (u*q),← Quaternion.coe_commutes,← mul_assoc,
    H',mul_assoc (b*star a), mul_inv_cancel_left₀ hne,mul_assoc,star_mul_self,← hn]

/-- Quaternion coordinates in the order 00,10,01,11. -/
def col (l : Line3) (x : Tensor3) (a : Fin 2) : Q4 :=
  ⟨readABC l x (a,0,0), readABC l x (a,1,0), readABC l x (a,0,1), readABC l x (a,1,1)⟩

theorem col_ext (l : Line3) {x y : Tensor3} (h : ∀ a, col l x a = col l y a) : x=y := by
  apply read_inj l
  funext ⟨a,b,c⟩
  fin_cases b <;> fin_cases c
  · exact congrArg (fun q : Q4 => q.re) (h a)
  · exact congrArg (fun q : Q4 => q.imJ) (h a)
  · exact congrArg (fun q : Q4 => q.imI) (h a)
  · exact congrArg (fun q : Q4 => q.imK) (h a)

/-- The local action of B and C rotations with no A rotation. -/
def bc (l : Line3) (s t : ℝ) (x : Tensor3) := act (l 1) s (act (l 0) t x)

theorem col_bc (l : Line3) (s t : ℝ) (x : Tensor3) (a : Fin 2) :
    col l (bc l s t x) a = qi s * col l x a * qj t := by
  apply Quaternion.ext <;> simp only [col,bc,act,read_bit] <;>
    simp [qi,qj,onBit,bitAt,rot] <;> ring

theorem col_inner (l : Line3) (s t : ℝ) (x : Tensor3) (a : Fin 2) :
    col l (cz (l 2) (bc l s t (cz (l 2) x))) a = qj t * col l x a * qi s := by
  apply Quaternion.ext <;> simp only [col,bc,act,read_cz,read_bit] <;>
    simp [qi,qj,onBit,bitAt,rot,cz] <;> ring

theorem synthesize (l : Line3) (x y : Tensor3) (u v : Q4)
    (hu : normSq u = 1) (hv : normSq v = 1) (h : ∀ i, u * col l x i * v = col l y i) :
    ryConverts [l 2,l 2] x y := by
  obtain ⟨a,b,c,rfl⟩ := eulerI u hu
  obtain ⟨d,e,f,rfl⟩ := eulerJ v hv
  obtain ⟨r,hr⟩ := layer_exists l 0 c d
  obtain ⟨s,hs⟩ := layer_exists l 0 e b
  obtain ⟨t,ht⟩ := layer_exists l 0 a f
  refine ⟨r,s,t,?_⟩
  simp only [hr,hs,ht,act_zero]
  change bc l a f (cz (l 2) (bc l e b (cz (l 2) (bc l c d x)))) = y
  apply col_ext l
  intro i
  rw [col_bc,col_inner,col_bc,← h]
  simp only [mul_assoc]

end
end ThreeGatesForRealThreeQubitConversion
