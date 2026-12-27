/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic.Linarith

/-! # One-sided polynomial signs and telescoping jumps -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

/-- Real-valued sign taking the values −1, 0 and 1. -/
def sg (x : ℝ) : ℝ := (SignType.sign x : ℝ)

@[simp] theorem sg_zero : sg 0 = 0 := by simp [sg]
theorem sg_pos {x : ℝ} (hx : 0<x) : sg x = 1 := by simp [sg,hx]
theorem sg_neg {x : ℝ} (hx : x<0) : sg x = -1 := by simp [sg,hx]
theorem sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by simp [sg,sign_mul]
theorem sg_pow (x : ℝ) (n : ℕ) : sg (x^n) = sg x ^ n := by
  induction n <;> simp [*,pow_succ,sg_mul,sg_pos]

/-- Sign of a real univariate polynomial at a point. -/
def val (p : ℝ[X]) (x : ℝ) := sg (p.eval x)
/-- Limiting sign along a filter, used where the sign is eventually constant. -/
def side (p : ℝ[X]) (l : Filter ℝ) := limUnder l (val p)
/-- Right sign minus left sign at a point. -/
def jump (p : ℝ[X]) (x : ℝ) := side p (𝓝[>] x) - side p (𝓝[<] x)

theorem side_eq {p : ℝ[X]} {l : Filter ℝ} [l.NeBot] {a : ℝ}
    (h : ∀ᶠ x in l, val p x = a) : side p l = a :=
  (tendsto_const_nhds.congr' (EventuallyEq.symm h) : Tendsto (val p) l (𝓝 a)).limUnder_eq

theorem nearby_sign {p : ℝ[X]} {x : ℝ} (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, val p y = val p x := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [p.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact (sg_neg hy).trans (sg_neg h).symm
  · filter_upwards [p.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact (sg_pos hy).trans (sg_pos h).symm

theorem eventually_side (p : ℝ[X]) (x : ℝ) (l : Filter ℝ) [l.NeBot] (h : l ≤ 𝓝 x)
    (k : ℝ) (hk : ∀ᶠ y in l, sg (y-x) = k) : ∀ᶠ y in l, val p y = side p l := by
  by_cases hp : p=0
  · subst p
    have H : ∀ᶠ y in l, val 0 y = 0 := by simp [val]
    rwa [side_eq H]
  obtain ⟨q,e,g⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have H : ∀ᶠ y in l, val p y = k^(p.rootMultiplicity x) * val q x := by
    filter_upwards [hk,(nearby_sign (mt dvd_iff_isRoot.mpr g : q.eval x ≠ 0)).filter_mono h] with y a b
    unfold val at *
    conv_lhs => rw [e,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,a,b]
  rwa [side_eq H]

theorem right_side (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, val p y = side p (𝓝[>] x) := by
  apply eventually_side _ _ _ nhdsWithin_le_nhds 1
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact sg_pos (sub_pos.mpr hy)
theorem left_side (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, val p y = side p (𝓝[<] x) := by
  apply eventually_side _ _ _ nhdsWithin_le_nhds (-1)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact sg_neg (sub_neg.mpr hy)

theorem jump_zero {p : ℝ[X]} {x : ℝ} (h : p.eval x ≠ 0) : jump p x = 0 := by
  have he := nearby_sign h
  rw [jump,side_eq (he.filter_mono nhdsWithin_le_nhds),side_eq (he.filter_mono nhdsWithin_le_nhds),sub_self]

theorem top_sign (p : ℝ[X]) : ∀ᶠ x in atTop, val p x = sg p.leadingCoeff := by
  by_cases h : 0 < p.degree
  · rcases le_total 0 p.leadingCoeff with a|a
    · have ha := a.lt_of_ne (leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt h)).symm
      filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg h a).eventually (eventually_gt_atTop 0)] with x hx
      exact (sg_pos hx).trans (sg_pos ha).symm
    · have ha := a.lt_of_ne (leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt h))
      filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos h a).eventually (eventually_lt_atBot 0)] with x hx
      exact (sg_neg hx).trans (sg_neg ha).symm
  · rw [eq_C_of_degree_le_zero (le_of_not_gt h)]
    simp [val]

/-- Sign at negative infinity, including zero for the zero polynomial. -/
def botVal (p : ℝ[X]) := sg ((-1)^p.natDegree * p.leadingCoeff)
theorem bot_sign (p : ℝ[X]) : ∀ᶠ x in atBot, val p x = botVal p := by
  have h := tendsto_neg_atBot_atTop.eventually (top_sign (p.comp (-X)))
  simpa [val,comp_neg_X_leadingCoeff_eq,botVal,mul_comm] using h

theorem near_right_extension {p : ℝ[X]} {l : Filter ℝ} {a : ℝ}
    (h : ∀ᶠ y in l, ∀ᶠ z in 𝓝 y, val p z = a) :
    ∀ᶠ y in l, side p (𝓝[>] y) = a := by
  filter_upwards [h] with y hy
  exact side_eq (hy.filter_mono nhdsWithin_le_nhds)

theorem telescope (p : ℝ[X]) (S : Finset ℝ) (hS : ∀ x ∉ S, jump p x = 0) :
    ∑ x ∈ S, jump p x = sg p.leadingCoeff - botVal p := by
  let F (t : ℝ) := side p (𝓝[>] t) - ∑ x ∈ S, if x ≤ t then jump p x else 0
  have hl : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro t
    have r := near_right_extension
      ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr (right_side p t))
    have l := near_right_extension
      ((eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Iio).mpr (left_side p t))
    have o : ∀ᶠ y in 𝓝 t, ∀ x ∈ S, x ≠ t → (x ≤ y ↔ x ≤ t) := by
      apply (eventually_all_finset S).mpr
      intro x _
      rcases lt_trichotomy x t with h|h|h
      · filter_upwards [lt_mem_nhds h] with y hy
        exact fun _ => iff_of_true hy.le h.le
      · simp [h]
      · filter_upwards [gt_mem_nhds h] with y hy
        exact fun _ => iff_of_false hy.not_ge h.not_ge
    filter_upwards [o,eventually_nhdsWithin_iff.mp r,eventually_nhdsWithin_iff.mp l] with y a b c
    rcases lt_trichotomy y t with h|h|h
    · unfold F
      rw [c h,sub_eq_sub_iff_sub_eq_sub,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single t]
      · simp [h.not_ge,jump]
      · intro z hz ne
        simp only [a z hz ne,sub_self]
      · intro ht; simp [hS t ht]
    · rw [h]
    · unfold F
      rw [b h]
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      by_cases ne : z=t
      · simp [ne,h.le]
      simp only [a z hz ne]
  have ht : ∀ᶠ x in atTop, ∀ᶠ y in 𝓝 x, val p y = sg p.leadingCoeff := by
    obtain ⟨a,ha⟩ := eventually_atTop.1 (top_sign p)
    filter_upwards [eventually_gt_atTop a] with x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ha y hy.le
  have hb : ∀ᶠ x in atBot, ∀ᶠ y in 𝓝 x, val p y = botVal p := by
    obtain ⟨a,ha⟩ := eventually_atBot.1 (bot_sign p)
    filter_upwards [eventually_lt_atBot a] with x hx
    filter_upwards [gt_mem_nhds hx] with y hy
    exact ha y hy.le
  obtain ⟨a,ha,ga⟩ := ((near_right_extension ht).and
    ((eventually_all_finset S).mpr (fun x _ => eventually_ge_atTop x))).exists
  obtain ⟨b,hb,gb⟩ := ((near_right_extension hb).and
    ((eventually_all_finset S).mpr (fun x _ => eventually_lt_atBot x))).exists
  have he := hl.apply_eq_of_preconnectedSpace a b
  unfold F at he
  rw [ha,hb,Finset.sum_congr (s₂:=S) (g:=fun x => jump p x) rfl
    (fun x hx => ite_eq_left (ga x hx)), Finset.sum_eq_zero
    (fun x hx => ite_eq_right (gb x hx).not_ge)] at he
  linarith

end QE
end
end ThreeGatesForRealThreeQubitConversion
