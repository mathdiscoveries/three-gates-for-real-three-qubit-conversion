/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Param

/-! # Uniform determination of sign queries from parameter signs -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

variable {σ : Type}

/-- Eventual signs at positive and negative infinity, in that order. -/
def ends (p : ℝ[X]) := (sg p.leadingCoeff,botVal p)

theorem observe_ends (p : Param σ) : Obs (fun x => ends (spec p x)) := by
  by_cases hp : 0 < p.natDegree
  · refine Obs.split p.leadingCoeff (observe_ends p.eraseLead)
      ((atom p.leadingCoeff).map fun s => (s,sg ((-1)^p.natDegree)*s)) ?_ ?_
    · intro x hx; rw [erase_spec hx]
    · intro x hx
      rw [ends,botVal,spec,leadingCoeff_map_of_leadingCoeff_ne_zero _ hx,
        natDegree_map_of_leadingCoeff_ne_zero _ hx,sg_mul]
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hp)]
    exact ((atom (p.coeff 0)).map fun s => (s,s)).of_eq (fun x => by simp [ends,botVal,spec])
termination_by p.natDegree
decreasing_by exact erase_lt hp

theorem spec_ne {p : Param σ} {x : σ → ℝ} (h : ev x p.leadingCoeff ≠ 0) : spec p x ≠ 0 :=
  leadingCoeff_ne_zero.mp (by rw [spec,leadingCoeff_map_of_leadingCoeff_ne_zero _ h];exact h)

theorem observe_index (p q : Param σ) : Obs (fun x => idxSum (spec p x) (spec q x)) := by
  by_cases hp : 0 < p.natDegree
  case neg =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hp)]
    simpa [spec,idx_const] using (constObs (σ:=σ) (0:ℝ))
  by_cases h : p.natDegree ≤ q.natDegree
  · exact Obs.split p.leadingCoeff (observe_index p.eraseLead q) (observe_index p (dropTerm p q))
      (fun x hx => by rw [erase_spec hx]) (fun x hx => drop_spec p q x hx)
  have swap := (observe_ends (p*q)).combine (observe_index q p) (fun e a => e.1-e.2-a)
  have he (x : σ → ℝ) (a : ev x p.leadingCoeff ≠ 0) (b : ev x q.leadingCoeff ≠ 0) :
      (ends (spec (p*q) x)).1 - (ends (spec (p*q) x)).2 - idxSum (spec q x) (spec p x) =
        idxSum (spec p x) (spec q x) := by
    have hmul : spec (p*q) x = spec p x * spec q x := by simp [spec]
    rw [hmul,sub_eq_iff_eq_add]
    exact (idx_recip _ _ (spec_ne a) (spec_ne b)).symm
  have hg : Obs (fun x => if ev x q.leadingCoeff = 0 then idxSum (spec p x) (spec q x)
      else (ends (spec (p*q) x)).1 - (ends (spec (p*q) x)).2 - idxSum (spec q x) (spec p x)) := by
    by_cases hq : 0 < q.natDegree
    · exact Obs.split q.leadingCoeff (observe_index p q.eraseLead) swap
        (fun x hx => by rw [ite_eq_left hx,erase_spec hx]) (fun x hx => by rw [ite_eq_right hx])
    · refine Obs.split q.leadingCoeff (constObs 0) swap ?_ (fun x hx => by rw [ite_eq_right hx])
      intro x hx
      rw [ite_eq_left hx]
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hq)] at hx ⊢
      simp [spec] at hx ⊢
      simp [hx,idx_zero]
  refine Obs.split p.leadingCoeff (observe_index p.eraseLead q) hg (fun x hx => by rw [erase_spec hx]) ?_
  intro x hx
  split
  · rfl
  exact he x hx (by assumption)
termination_by (p.natDegree+q.natDegree,p.natDegree)
decreasing_by
  all_goals first | have := erase_lt hp; have := erase_lt hq; omega |
    have := erase_lt hp; have := drop_lt p q hp h; omega | have := erase_lt hp; omega

end QE
end
end ThreeGatesForRealThreeQubitConversion
