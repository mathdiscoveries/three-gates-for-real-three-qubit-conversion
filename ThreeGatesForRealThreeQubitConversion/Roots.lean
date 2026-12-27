/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Definitions
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.Linarith

/-! # Algebraicity of specialized coefficients and finite sampling of sign cells -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Polynomial Filter Topology

/-- The subfield of real numbers algebraic over the rationals. -/
abbrev AlgReal := algebraicClosure ℚ ℝ

theorem specialized_lift (x y : Tensor3) (hx : ∀ i, IsAlgebraic ℚ (x i))
    (hy : ∀ i, IsAlgebraic ℚ (y i)) (p : TestPoly) :
    specializeAt x y p ∈ lifts (algebraMap AlgReal ℝ) := by
  have alg (a : ℝ) (ha : IsAlgebraic ℚ a) :
      C a ∈ lifts (algebraMap AlgReal ℝ) :=
    C'_mem_lifts ⟨⟨a,mem_algebraicClosure_iff.mpr ha⟩,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [specializeAt,MvPolynomial.eval₂_C,RingHom.comp_apply]
    exact alg _ (mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℝ).algebraMap_mem a))
  | add p q hp hq =>
    unfold specializeAt at *
    rw [MvPolynomial.eval₂_add]
    exact add_mem hp hq
  | mul_X p n hp =>
    unfold specializeAt at *
    rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    apply mul_mem hp
    cases n with
    | none => exact X_mem_lifts _
    | some k =>
      simp only [Option.elim]
      apply alg
      split <;> [apply hy;apply hx]

theorem algebraic_root {p : ℝ[X]} (hp : p ∈ lifts (algebraMap AlgReal ℝ))
    (hn : p ≠ 0) (r : ℝ) (hr : p.eval r = 0) : IsAlgebraic ℚ r := by
  obtain ⟨q,rfl⟩ := (mem_lifts p).mp hp
  by_contra h
  have ht : Transcendental ℚ r := h
  apply ht.algebraicClosure
  exact ⟨q,by intro e; simp [e] at hn,by rw [aeval_def,← eval_map]; exact hr⟩

/-- The two strict comparisons of t with each point of a finite root set. -/
def cell (R : Finset ℝ) (t : ℝ) (r : R) : Bool × Bool := (decide (t<r.val),decide (r.val<t))

theorem cell_algebraic (R : Finset ℝ) (hR : ∀ r ∈ R, IsAlgebraic ℚ r) (t : ℝ) :
    ∃ s : ℝ, IsAlgebraic ℚ s ∧ cell R t = cell R s := by
  by_cases ht : t ∈ R
  · exact ⟨_,hR _ ht,rfl⟩
  have H : ∀ᶠ s in 𝓝 t, ∀ r : R, cell R t r = cell R s r := by
    apply eventually_all.mpr
    intro r
    have ne : t ≠ r.val := fun e => ht (e.symm ▸ r.property)
    rcases ne.lt_or_gt with h|h
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [cell,h,hs,h.not_gt,hs.not_gt]
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [cell,h,hs,h.not_gt,hs.not_gt]
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (ha.trans hb)
  refine ⟨q,mem_algebraicClosure_iff.mp ?_,funext (hab ⟨hq,hq'⟩)⟩
  simp

theorem cell_samples (R : Finset ℝ) (hR : ∀ r ∈ R, IsAlgebraic ℚ r) :
    ∃ S : Finset ℝ, (∀ s ∈ S, IsAlgebraic ℚ s) ∧
      ∀ t : ℝ, ∃ s ∈ S, ∀ r ∈ R, (t < r ↔ s < r) ∧ (r < t ↔ r < s) := by
  classical
  let C := Set.range (cell R)
  have h (c : C) : ∃ s, IsAlgebraic ℚ s ∧ c.val = cell R s := by
    obtain ⟨t,ht⟩ := c.property
    rw [← ht]
    exact cell_algebraic R hR t
  choose f hf he using h
  refine ⟨(Set.finite_range f).toFinset,?_,?_⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨c,rfl⟩
    exact hf c
  · intro t
    let c : C := ⟨cell R t,t,rfl⟩
    refine ⟨f c,by rw [Set.Finite.mem_toFinset]; exact ⟨c,rfl⟩,?_⟩
    intro r hr
    have eq : cell R t ⟨r,hr⟩ = cell R (f c) ⟨r,hr⟩ := congrFun (he c) _
    simpa [cell] using eq

theorem sign_transfer (p : ℝ[X]) (t s : ℝ)
    (h : ∀ r, p ≠ 0 → p.eval r = 0 → (t < r ↔ s < r) ∧ (r < t ↔ r < s)) :
    (p.eval t < 0 → p.eval s < 0) ∧ (p.eval t ≤ 0 → p.eval s ≤ 0) := by
  by_cases hp : p = 0
  · simp [hp]
  suffices g : p.eval t ≤ 0 → 0 ≤ p.eval s → p.eval t = 0 ∧ p.eval s = 0 by
    exact ⟨fun ht => lt_of_not_ge fun hs => ht.ne (g ht.le hs).1,
      fun ht => le_of_not_gt fun hs => hs.ne' (g ht hs.le).2⟩
  intro ht hs
  rcases le_total t s with hts|hst
  · obtain ⟨r,⟨a,b⟩,hr⟩ := intermediate_value_Icc hts p.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ht,hs⟩)
    obtain ⟨c,d⟩ := h r hp hr
    rw [show t=r by grind,show s=r by grind]
    exact ⟨hr,hr⟩
  · obtain ⟨r,⟨a,b⟩,hr⟩ := intermediate_value_Icc' hst p.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ht,hs⟩)
    obtain ⟨c,d⟩ := h r hp hr
    rw [show t=r by grind,show s=r by grind]
    exact ⟨hr,hr⟩

/-- Algebraic inputs give algebraic coefficients and a finite algebraic sample.
Every sample covering the roots and gaps preserves existential acceptance. -/
theorem finite_root_test (B : Branches) (x y : RealUnit3)
    (hx : ∀ b, IsAlgebraic ℚ (x.val b)) (hy : ∀ b, IsAlgebraic ℚ (y.val b)) :
    (∀ branch ∈ B, ∀ a ∈ branch, ∀ n : ℕ,
      IsAlgebraic ℚ ((specializeAt x y a.1).coeff n)) ∧
    (∃ S : Finset ℝ, samples B x y S ∧ ∀ s ∈ S, IsAlgebraic ℚ s) ∧
    ∀ S : Finset ℝ, samples B x y S →
      ((∃ t, passes B x y t) ↔ ∃ t ∈ S, passes B x y t) := by
  classical
  have hl := specialized_lift x y hx hy
  refine ⟨?_,?_,?_⟩
  · intro b _ a _ n
    obtain ⟨z,hz⟩ := (lifts_iff_coeff_lifts _).mp (hl a.1) n
    rw [← hz]
    exact mem_algebraicClosure_iff.mp z.property
  · let R := B.flatten.toFinset.biUnion (fun a => (specializeAt x y a.1).roots.toFinset)
    have hR : ∀ r ∈ R, IsAlgebraic ℚ r := by
      intro r hr
      obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hr
      rw [Multiset.mem_toFinset,mem_roots'] at ha
      exact algebraic_root (hl _) ha.1 r ha.2
    obtain ⟨S,hS,hs⟩ := cell_samples R hR
    refine ⟨S,?_,hS⟩
    intro t
    obtain ⟨s,h1,h2⟩ := hs t
    refine ⟨s,h1,?_⟩
    intro b hb a ha r hn hr
    apply h2
    exact Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b,hb,ha⟩),
      Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hr)⟩
  · intro S hS
    refine ⟨?_,fun ⟨t,_,ht⟩ => ⟨t,ht⟩⟩
    rintro ⟨t,b,hb,ht⟩
    obtain ⟨s,hs,he⟩ := hS t
    refine ⟨s,hs,b,hb,?_⟩
    intro a ha
    have h := ht a ha
    have g := sign_transfer _ t s (he b hb a ha)
    dsimp only at h ⊢
    split at h <;> [rw [ite_eq_left (by assumption)]; rw [ite_eq_right (by assumption)]] <;> [exact g.1 h;exact g.2 h]

end
end ThreeGatesForRealThreeQubitConversion
