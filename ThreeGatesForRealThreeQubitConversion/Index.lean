/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Jump
public import Mathlib.Algebra.Polynomial.Derivative

/-! # A signed pole count and the Euclidean recurrence -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

/-- Polynomial witness to a pole of q divided by p after cancellation for nonzero p. -/
def pole (p q : ℝ[X]) (x : ℝ) :=
  ∃ a b : ℝ[X], p*b = q*a ∧ a.eval x = 0 ∧ b.eval x ≠ 0

/-- Signed jump of the product at a pole and zero elsewhere. -/
def loc (p q : ℝ[X]) (x : ℝ) := if pole p q x then jump (p*q) x else 0

theorem regular {p : ℝ[X]} {x : ℝ} (h : p.eval x ≠ 0) (q : ℝ[X]) : loc p q x = 0 := by
  unfold loc
  split
  · next hp =>
      obtain ⟨a,b,he,ha,hb⟩ := hp
      have g := congrArg (eval x) he
      simp [ha,h,hb] at g
  · rfl

theorem jump_congr {p q : ℝ[X]} {x : ℝ}
    (h : ∀ᶠ t in 𝓝[≠] x, val p t = val q t) : jump p x = jump q x := by
  have hl : 𝓝[<] x ≤ 𝓝[≠] x := nhdsWithin_mono _ (fun _ a => ne_of_lt a)
  have hr : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono _ (fun _ a => ne_of_gt a)
  rw [jump,jump,side_eq (EventuallyEq.trans (h.filter_mono hr) (right_side q x)),
    side_eq (EventuallyEq.trans (h.filter_mono hl) (left_side q x))]

theorem loc_factor (p q r : ℝ[X]) (hr : r ≠ 0) (x : ℝ) :
    loc (r*p) (r*q) x = loc p q x := by
  have h : pole (r*p) (r*q) x ↔ pole p q x := by
    simp only [pole,mul_assoc,mul_right_inj' hr]
  have j : jump (r*p*(r*q)) x = jump (p*q) x := by
    apply jump_congr
    filter_upwards [(eventually_cofinite_not_isRoot hr).filter_mono (nhdsNE_le_cofinite x)] with t ht
    have hp : 0 < (r.eval t)^2 := sq_pos_of_ne_zero ht
    rw [show r*p*(r*q)=r^2*(p*q) by ring,val,val,eval_mul,eval_pow,sg_mul,sg_pos hp,one_mul]
  simp only [loc,h,j]

theorem loc_pole {p q : ℝ[X]} {x : ℝ} (hp : p.eval x = 0) (hq : q.eval x ≠ 0) :
    loc p q x = jump (p*q) x :=
  ite_eq_left (show pole p q x from ⟨p,q,mul_comm ..,hp,hq⟩)

theorem loc_rules (p q : ℝ[X]) (x : ℝ) (hp : p ≠ 0) :
    loc p q x + loc q p x = jump (p*q) x ∧
    ∀ a : ℝ[X], loc p (q+p*a) x = loc p q x := by
  by_cases h : p.eval x = 0
  · by_cases g : q.eval x = 0
    · obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from h)
      obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from g)
      have hn : u ≠ 0 := fun e => hp (by rw [hu,e,mul_zero])
      have lt : u.natDegree < p.natDegree := by
        rw [hu,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]; omega
      obtain ⟨hs,ha⟩ := loc_rules u v x hn
      rw [hu,hv,loc_factor _ _ _ (X_sub_C_ne_zero _),loc_factor _ _ _ (X_sub_C_ne_zero _)]
      constructor
      · rw [hs]
        symm
        apply jump_congr
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t ≠ x := ht
        rw [show (X-C x)*u*((X-C x)*v) = (X-C x)^2*(u*v) by ring,val,val,eval_mul,eval_pow,
          eval_sub,eval_X,eval_C,sg_mul,sg_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)),one_mul]
      · intro a
        rw [mul_assoc,← mul_add,loc_factor _ _ _ (X_sub_C_ne_zero _),ha]
    · constructor
      · rw [loc_pole h g,regular g,add_zero]
      · intro a
        have ne : (q+p*a).eval x ≠ 0 := by simp [h,g]
        rw [loc_pole h ne,loc_pole h g]
        apply jump_congr
        filter_upwards [(nearby_sign ne).filter_mono nhdsWithin_le_nhds,
          (nearby_sign g).filter_mono nhdsWithin_le_nhds] with t ht hk
        rw [val,val,eval_mul,eval_mul,sg_mul,sg_mul]
        unfold val at ht hk
        rw [ht,hk,eval_add,eval_mul,h,zero_mul,add_zero]
  · rw [regular h,zero_add]
    refine ⟨?_,fun a => regular h _⟩
    by_cases g : q.eval x = 0
    · rw [loc_pole g h,mul_comm]
    · rw [regular g,jump_zero (by rw [eval_mul];exact mul_ne_zero h g)]
termination_by p.natDegree

/-- Sum of local jumps over distinct denominator roots, with twice the usual unit weight. -/
def idxSum (p q : ℝ[X]) := ∑ x ∈ p.roots.toFinset, loc p q x

theorem idx_add (p q a : ℝ[X]) (hp : p ≠ 0) : idxSum p (q+p*a) = idxSum p q :=
  Finset.sum_congr rfl (fun x _ => (loc_rules p q x hp).2 a)

theorem idx_recip (p q : ℝ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    idxSum p q + idxSum q p = sg (p*q).leadingCoeff - botVal (p*q) := by
  let S := (p*q).roots.toFinset
  have mp (x : ℝ) : x ∈ S ↔ p.eval x = 0 ∨ q.eval x = 0 := by
    simp [S,mem_roots (mul_ne_zero hp hq),IsRoot,eval_mul]
  have ext (a b : ℝ[X]) (ha : a ≠ 0) (hs : ∀ x, a.eval x = 0 → x ∈ S) :
      idxSum a b = ∑ x ∈ S, loc a b x := by
    apply Finset.sum_subset
    · intro x hx
      exact hs x ((mem_roots ha).mp (Multiset.mem_toFinset.mp hx))
    · intro x _ hx
      exact regular (fun e => hx (Multiset.mem_toFinset.mpr ((mem_roots ha).mpr e))) b
  rw [ext p q hp (fun x h => (mp x).mpr (.inl h)),ext q p hq (fun x h => (mp x).mpr (.inr h)),
    ← Finset.sum_add_distrib,Finset.sum_congr (s₂:=S) (g:=jump (p*q)) rfl
      (fun x _ => (loc_rules p q x hp).1)]
  apply telescope
  intro x hx
  apply jump_zero
  exact fun e => hx (Multiset.mem_toFinset.mpr ((mem_roots (mul_ne_zero hp hq)).mpr e))

theorem loc_simple (x : ℝ) (r b : ℝ[X]) (h : r.eval x ≠ 0) :
    loc ((X-C x)*r) b x = 2*sg (r.eval x*b.eval x) := by
  by_cases g : b.eval x = 0
  · obtain ⟨v,rfl⟩ := dvd_iff_isRoot.mpr (show b.IsRoot x from g)
    rw [loc_factor r v _ (X_sub_C_ne_zero _),regular h,g,mul_zero,sg_zero,mul_zero]
  rw [loc_pole (by simp) g,mul_assoc,jump]
  have H := nearby_sign (p:=r*b) (x:=x) (by rw [eval_mul]; exact mul_ne_zero h g)
  have right : ∀ᶠ y in 𝓝[>] x, val ((X-C x)*(r*b)) y = val (r*b) x := by
    filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with y hy he
    rw [← he,val,val,eval_mul,eval_sub,eval_X,eval_C,sg_mul,sg_pos (sub_pos.mpr hy),one_mul]
  have left : ∀ᶠ y in 𝓝[<] x, val ((X-C x)*(r*b)) y = -val (r*b) x := by
    filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with y hy he
    rw [← he,val,val,eval_mul,eval_sub,eval_X,eval_C,sg_mul,sg_neg (sub_neg.mpr hy),neg_one_mul]
  rw [side_eq right,side_eq left,val,eval_mul]
  ring

theorem loc_query (p q : ℝ[X]) (hp : p ≠ 0) (x : ℝ) (h : p.eval x = 0) :
    loc p (derivative p*q) x = 2*val q x := by
  obtain ⟨r,e,g⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hr : r.eval x ≠ 0 := mt dvd_iff_isRoot.mpr g
  generalize p.rootMultiplicity x = n at e
  cases n with
  | zero => simp at e; exact (hr (e ▸ h)).elim
  | succ n =>
    let A := X-C x
    let b := (C ((n:ℝ)+1) * r + A * derivative r) * q
    have d : derivative p*q = A^n*b := by
      rw [e,derivative_mul,derivative_pow_succ,derivative_sub,derivative_X,derivative_C,pow_succ]
      unfold b A
      ring
    rw [d,e,pow_succ,mul_assoc,loc_factor _ _ _ (pow_ne_zero n (X_sub_C_ne_zero x)),loc_simple _ _ _ hr]
    have he : r.eval x * b.eval x = (((n:ℝ)+1) * (r.eval x)^2) * q.eval x := by
      simp [b,A];ring
    rw [he,sg_mul,sg_pos (by positivity : 0 < ((n:ℝ)+1) * (r.eval x)^2),one_mul,val]

theorem query (p q : ℝ[X]) :
    ∑ x ∈ p.roots.toFinset, val q x = idxSum p (derivative p*q)/2 := by
  by_cases h : p=0
  · simp [h,idxSum]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx =>
    (loc_query p q h x ((mem_roots h).mp (Multiset.mem_toFinset.mp hx))).symm

end QE
end
end ThreeGatesForRealThreeQubitConversion
