/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.TwoRegion
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # The two relative open regions exclude almost sure costs two and three for measures of full support -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open MeasureTheory

/-- Use the other open region to exclude an almost sure value. -/
theorem exclude_cost [MeasurableSpace (RealUnit3 × RealUnit3)]
    (μ : Measure (RealUnit3 × RealUnit3))
    (hs : ∀ U, IsOpen U → U.Nonempty → μ U ≠ 0)
    (a b : RealUnit3) (ε : ℝ) (he : 0 < ε) (m n : ℕ) (hne : m ≠ n)
    (h : ∀ x y : RealUnit3, separation x a + separation y b < ε → costIs x y m) :
    ¬ ∀ᵐ p ∂μ, costIs p.1 p.2 n := by
  let f (p : RealUnit3 × RealUnit3) := separation p.1 a + separation p.2 b
  have hc : Continuous f := by
    unfold f separation
    apply Continuous.add <;> apply Continuous.sqrt <;> apply continuous_finsetSum <;>
      intro i _ <;> apply Continuous.pow <;> apply Continuous.sub
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const
  have hi : (a,b) ∈ {p | f p < ε} := by simpa [f,separation] using he
  intro hh
  apply hs _ (isOpen_lt hc continuous_const) ⟨_,hi⟩
  refine measure_mono_null ?_ (ae_iff.mp hh)
  intro p hp hn
  obtain ⟨⟨w,hw,g⟩,lo⟩ := h p.1 p.2 hp
  obtain ⟨⟨v,hv,k⟩,lb⟩ := hn
  exact hne (le_antisymm ((lo v k).trans_eq hv) ((lb w g).trans_eq hw))

/-- The final almost-everywhere consequence in the proof of sharpness. -/
theorem costs_not_ae [MeasurableSpace (RealUnit3 × RealUnit3)]
    (μ : Measure (RealUnit3 × RealUnit3))
    (hs : ∀ U, IsOpen U → U.Nonempty → μ U ≠ 0) :
    (¬ ∀ᵐ p ∂μ, costIs p.1 p.2 2) ∧ (¬ ∀ᵐ p ∂μ, costIs p.1 p.2 3) := by
  obtain ⟨ha,hb,h⟩ := distance_three_region
  obtain ⟨hc,hd,ε,he,k⟩ := distance_two_region
  exact ⟨exclude_cost μ hs ⟨_,ha⟩ ⟨_,hb⟩ (1/3) (by norm_num) 3 2 (by decide) h,
    exclude_cost μ hs ⟨_,hc⟩ ⟨_,hd⟩ ε he 2 3 (by decide) k⟩

end
end ThreeGatesForRealThreeQubitConversion
