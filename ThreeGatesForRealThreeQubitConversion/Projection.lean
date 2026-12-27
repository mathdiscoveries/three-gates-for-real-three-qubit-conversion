/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Patterns
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Sampling a sign condition on the real line by critical points and tails -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

theorem probe (p : ℝ[X]) (t : ℝ) (F : ℝ → Prop) (ht : F t)
    (h : ∀ y, (∀ z ∈ p.roots.toFinset, (t < z ↔ y < z) ∧ (z < t ↔ z < y)) → F y) :
    (∃ y ∈ p.roots.toFinset, F y) ∨ (∃ y ∈ p.derivative.roots.toFinset, F y) ∨
    (∀ᶠ y in atBot, F y) ∨ (∀ᶠ y in atTop, F y) := by
  let S := p.roots.toFinset
  by_cases e : t ∈ S
  · exact .inl ⟨t,e,ht⟩
  right
  let L := S.filter (· < t)
  let R := S.filter (t < ·)
  by_cases hl : L.Nonempty
  case neg =>
    right; left
    filter_upwards [(eventually_all_finset S).mpr (fun x _ => eventually_lt_atBot x)] with y hy
    apply h
    intro z hz
    have a : t < z := lt_of_le_of_ne (le_of_not_gt (fun g => hl ⟨z,Finset.mem_filter.mpr ⟨hz,g⟩⟩))
      (fun g => e (g.symm ▸ hz))
    have b := hy z hz
    exact ⟨iff_of_true a b,iff_of_false a.not_gt b.not_gt⟩
  by_cases hr : R.Nonempty
  case neg =>
    right; right
    filter_upwards [(eventually_all_finset S).mpr (fun x _ => eventually_gt_atTop x)] with y hy
    apply h
    intro z hz
    have a : z < t := lt_of_le_of_ne (le_of_not_gt (fun g => hr ⟨z,Finset.mem_filter.mpr ⟨hz,g⟩⟩))
      (fun g => e (g ▸ hz))
    have b := hy z hz
    exact ⟨iff_of_false a.not_gt b.not_gt,iff_of_true a b⟩
  left
  let a := L.max' hl
  let b := R.min' hr
  obtain ⟨ha,hat⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  obtain ⟨hb,hbt⟩ := Finset.mem_filter.mp (R.min'_mem hr)
  obtain ⟨hp,hpa⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp ha)
  have hpb := (mem_roots hp).mp (Multiset.mem_toFinset.mp hb)
  have hg : p.derivative ≠ 0 := by
    intro hg
    have eq := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hg)
    have h0 : p.eval a = 0 := hpa
    rw [eq,eval_C] at h0
    exact hp (eq.trans (by simp [h0]))
  obtain ⟨y,⟨hy,hz⟩,he⟩ := exists_hasDerivAt_eq_zero (hat.trans hbt) p.continuousOn
    ((show p.eval a = 0 from hpa).trans (show p.eval b = 0 from hpb).symm)
    (fun x _ => p.hasDerivAt x)
  refine ⟨y,Multiset.mem_toFinset.mpr ((mem_roots hg).mpr he),h y ?_⟩
  intro z hZ
  rcases lt_trichotomy z t with l|l|l
  · have lt : z < y := lt_of_le_of_lt (Finset.le_max' L _ (Finset.mem_filter.mpr ⟨hZ,l⟩)) hy
    exact ⟨iff_of_false l.not_gt lt.not_gt,iff_of_true l lt⟩
  · exact (e (l ▸ hZ)).elim
  · have lt : y < z := lt_of_lt_of_le hz (Finset.min'_le R _ (Finset.mem_filter.mpr ⟨hZ,l⟩))
    exact ⟨iff_of_true l lt,iff_of_false l.not_gt lt.not_gt⟩

theorem same_val (p : ℝ[X]) (t y : ℝ)
    (h : ∀ z ∈ p.roots.toFinset, (t < z ↔ y < z) ∧ (z < t ↔ z < y)) :
    val p t = val p y := by
  by_cases hp : p=0
  · simp [hp,val]
  have H (a b : ℝ) (g : ∀ z ∈ p.roots.toFinset, (a < z ↔ b < z) ∧ (z < a ↔ z < b))
      (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) : a=b := by
    rcases le_total a b with hab|hba
    · obtain ⟨z,⟨u,v⟩,hz⟩ := intermediate_value_Icc hab p.continuousOn ⟨ha,hb⟩
      obtain ⟨c,d⟩ := g z (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz))
      grind
    · obtain ⟨z,⟨u,v⟩,hz⟩ := intermediate_value_Icc' hba p.continuousOn ⟨ha,hb⟩
      obtain ⟨c,d⟩ := g z (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz))
      grind
  have u := H t y h
  have v := H y t fun z hz => ⟨(h z hz).1.symm,(h z hz).2.symm⟩
  by_cases e : t=y
  · rw [e]
  rcases lt_trichotomy (p.eval t) 0 with a|a|a
  · exact (sg_neg a).trans (sg_neg (lt_of_not_ge fun b => e (u a.le b))).symm
  · rcases le_total (p.eval y) 0 with b|b
    · exact (e (v b a.ge).symm).elim
    · exact (e (u a.le b)).elim
  · exact (sg_pos a).trans (sg_pos (lt_of_not_ge fun b => e (v b a.le).symm)).symm

variable {σ ι : Type} [Fintype ι]

theorem observe_realizes (f : ι → Param σ) (a : ι → SignType) :
    Obs (fun x => ∃ t, realizes f a x t) := by
  let P (s : Finset ι) := ∏ i ∈ s, f i
  have h₁ := obs_exists (fun s x => ∃ t ∈ (spec (P s) x).roots.toFinset, realizes f a x t)
    (fun s => obs_root (P s) f a)
  have h₂ := obs_exists (fun s x => ∃ t ∈ (spec (derivative (P s)) x).roots.toFinset, realizes f a x t)
    (fun s => obs_root (derivative (P s)) f a)
  have h₃ := obs_forall (fun i x => (ends (spec (f i) x)).2 = (a i : ℝ))
    (fun i => (observe_ends (f i)).map (fun z => z.2 = (a i:ℝ)))
  have h₄ := obs_forall (fun i x => (ends (spec (f i) x)).1 = (a i : ℝ))
    (fun i => (observe_ends (f i)).map (fun z => z.1 = (a i:ℝ)))
  refine (h₁.combine (h₂.combine (h₃.combine h₄ Or) Or) Or).of_eq ?_
  intro x
  have lo := eventually_all.mpr (fun i => bot_sign (spec (f i) x))
  have hi := eventually_all.mpr (fun i => top_sign (spec (f i) x))
  apply propext
  constructor
  · rintro (⟨_,t,_,ht⟩|⟨_,t,_,ht⟩|g|g)
    · exact ⟨t,ht⟩
    · exact ⟨t,ht⟩
    · obtain ⟨t,h⟩ := lo.exists
      exact ⟨t,fun i => (h i).trans (g i)⟩
    · obtain ⟨t,h⟩ := hi.exists
      exact ⟨t,fun i => (h i).trans (g i)⟩
  · rintro ⟨t,ht⟩
    let S := Finset.univ.filter fun i => spec (f i) x ≠ 0
    have hp : spec (P S) x = ∏ i ∈ S, spec (f i) x := Polynomial.map_prod ..
    have hn : spec (P S) x ≠ 0 := by
      rw [hp]
      exact Finset.prod_ne_zero_iff.mpr (fun i h => (Finset.mem_filter.mp h).2)
    have g (y : ℝ) (h : ∀ z ∈ (spec (P S) x).roots.toFinset, (t<z ↔ y<z) ∧ (z<t ↔ z<y)) :
        realizes f a x y := by
      intro i
      rw [← ht i]
      symm
      apply same_val
      intro z hz
      obtain ⟨hi,hz⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp hz)
      apply h
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots hn,IsRoot,hp,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) hz
    rcases probe _ _ _ ht g with h|h|h|h
    · exact .inl ⟨S,h⟩
    · exact .inr (.inl ⟨S,by simpa only [spec,derivative_map] using h⟩)
    · obtain ⟨y,g,k⟩ := (lo.and h).exists
      exact .inr (.inr (.inl fun i => (g i).symm.trans (k i)))
    · obtain ⟨y,g,k⟩ := (hi.and h).exists
      exact .inr (.inr (.inr fun i => (g i).symm.trans (k i)))

end QE
end
end ThreeGatesForRealThreeQubitConversion
