/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.RankOne
public import ThreeGatesForRealThreeQubitConversion.Local

/-! # Tests for prescribed short words and the unrestricted minimum -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem one_exact (l : Line3) (x y : Tensor3) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ryConverts [l 2] x y ↔ oneTest l x y := by
  constructor
  · intro h
    have he := spectator l hx (by simp) h
    refine ⟨he,?_⟩
    rcases (radius_le l x hx).eq_or_lt with g|g
    · exact Or.inl g
    obtain ⟨H,a⟩ := frame_exists l x hx
    obtain ⟨G,b⟩ := frame_exists l y hy
    exact Or.inr ⟨g,H,G,a,b,(frame_iff l x y H G he g a b).mp h⟩
  · rintro ⟨he,g|⟨g,H,G,a,b,t⟩⟩
    · exact rank_one l x y hx hy he g
    exact (frame_iff l x y H G he g a b).mpr t

/-- Exact BC test and frame independence at a common radius below one. -/
theorem one_criterion (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 2] x y ↔ oneTest l x y) ∧
    (radius l x = radius l y → radius l x < 1 →
      (∃ H G, frame l x H ∧ frame l y G) ∧
      ∀ H G, frame l x H → frame l y G →
        (ryConverts [l 2] x y ↔ traceTest (radius l x) H G)) := by
  refine ⟨one_exact l _ _ (unit_dot x) (unit_dot y),fun he g => ⟨?_,fun H G => frame_iff l x y H G he g⟩⟩
  obtain ⟨H,hH⟩ := frame_exists l _ (unit_dot x)
  obtain ⟨G,hG⟩ := frame_exists l _ (unit_dot y)
  exact ⟨H,G,hH,hG⟩

/-- Repeated-edge and ordered distinct-edge criteria. -/
theorem two_criteria (l : Line3) (x y : RealUnit3) :
    (ryConverts [l 2, l 2] x y ↔ radius l x = radius l y) ∧
    (ryConverts [l 0, l 2] x y ↔ distinctTest l x y) := by
  refine ⟨⟨spectator l (unit_dot x) (by simp),(ordered_conversion l x y).2.2⟩,?_⟩
  rw [first_ab,distinctTest]
  apply exists_congr
  intro s
  apply exists_congr
  intro t
  rw [one_exact l _ _ ((initial_dot ..).trans (unit_dot x)) (unit_dot y),
    ← initial_iff l _ _ (unit_dot x)]
  exact ⟨fun h => ⟨h.1,h⟩,And.right⟩

theorem edge_line (e : Edge3) : ∃ l : Line3, l 2 = e := ⟨Equiv.swap 2 e,Equiv.swap_apply_left ..⟩

theorem accepts_word (x y : RealUnit3) (n : ℕ) :
    accepts x y n ↔ n < 3 ∧ ∃ w : List Edge3, w.length = n ∧ ryConverts w x y := by
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,l,h⟩|⟨rfl,l,h|h⟩)
    · exact ⟨by decide,[],rfl,(zero_criterion ..).mpr h⟩
    · exact ⟨by decide,[l 2],rfl,(one_criterion ..).1.mpr h⟩
    · exact ⟨by decide,[l 2,l 2],rfl,(two_criteria ..).1.mpr h⟩
    · exact ⟨by decide,[l 0,l 2],rfl,(two_criteria ..).2.mpr h⟩
  · rintro ⟨hn,w,rfl,h⟩
    match w with
    | [] => exact Or.inl ⟨rfl,(zero_criterion ..).mp h⟩
    | [e] =>
      obtain ⟨l,rfl⟩ := edge_line e
      exact Or.inr (Or.inl ⟨rfl,l,(one_criterion ..).1.mp h⟩)
    | [e,f] =>
      refine Or.inr (Or.inr ⟨rfl,?_⟩)
      by_cases he : e=f
      · subst f
        obtain ⟨l,rfl⟩ := edge_line e
        exact ⟨l,Or.inl ((two_criteria ..).1.mp h)⟩
      · obtain ⟨l,rfl,rfl⟩ := line_for he
        exact ⟨l,Or.inr ((two_criteria ..).2.mp h)⟩
    | _::_::_::_ => simp at hn; omega

/-- First accepted cost below three, with three as the fallback. -/
theorem first_success (x y : RealUnit3) (n : ℕ) :
    costIs x y n ↔ n ≤ 3 ∧ (n = 3 ∨ accepts x y n) ∧
      ∀ k : ℕ, k < n → ¬ accepts x y k := by
  obtain ⟨w,hw,_,g⟩ := upper (Equiv.refl _) x y
  constructor
  · rintro ⟨p,h⟩
    have hn := (h w g).trans_eq hw
    refine ⟨hn,hn.eq_or_lt.imp_right (fun h' => (accepts_word ..).mpr ⟨h',p⟩),?_⟩
    intro k hk ha
    obtain ⟨_,v,hv,he⟩ := (accepts_word ..).mp ha
    exact hk.not_ge ((h v he).trans_eq hv)
  · rintro ⟨hn,h,he⟩
    constructor
    · rcases h with rfl|h
      · exact ⟨w,hw,g⟩
      exact ((accepts_word ..).mp h).2
    · intro v hv
      by_contra! h'
      exact he _ h' ((accepts_word ..).mpr ⟨h'.trans_le hn,v,rfl,hv⟩)

end
end ThreeGatesForRealThreeQubitConversion
