/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Differential

/-! # Full rank and local openness at the two-gate sample -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Filter Topology

theorem turn_apply (i : Fin 3) (x : Tensor3) : turn i x = onBit i J x := rfl

/-- Eliminate the eight variables in the radial and angular block. -/
theorem no_kernel (v : Tensor3) (h : deriv10 (0,v) = 0) : v = 0 := by
  have c0 : control 0 = (0,0,0) := rfl
  have c1 : control 1 = (0,0,1) := rfl
  have c2 : control 2 = (0,1,0) := rfl
  have c3 : control 3 = (0,1,1) := rfl
  have c4 : control 4 = (1,0,0) := rfl
  have c5 : control 5 = (1,0,1) := rfl
  have c6 : control 6 = (1,1,0) := rfl
  have c7 : control 7 = (1,1,1) := rfl
  simp only [deriv10,deriv9,deriv8,deriv7,deriv6,deriv5,deriv4,deriv3,deriv2,deriv1,deriv0,
    Function.comp_apply,turn_apply,ContinuousLinearMap.id_apply,c0,c1,c2,c3,c4,c5,c6,c7] at h
  have e0 := congrFun h (0,0,0)
  have e1 := congrFun h (0,0,1)
  have e2 := congrFun h (0,1,0)
  have e3 := congrFun h (0,1,1)
  have e4 := congrFun h (1,0,0)
  have e5 := congrFun h (1,0,1)
  have e6 := congrFun h (1,1,0)
  have e7 := congrFun h (1,1,1)
  norm_num [onBit,cz,bitAt,J,sampleX] at e0 e1 e2 e3 e4 e5 e6 e7
  field_simp at e0 e1 e2 e3 e4 e5 e6 e7
  funext ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num <;>
    linarith only [e0,e1,e2,e3,e4,e5,e6,e7]

/-- Keep the source and return the output of the scaled circuit as second component. -/
def chart (p : Input) : Input := (p.1,path10 p)
/-- Center pair for the two-gate region. -/
def center : Input := (sampleX,sampleY)

theorem chart_open : Set.range chart ∈ 𝓝 center := by
  obtain ⟨hv,L,hL,he⟩ := path10_diff
  have hb : chart base = center := Prod.ext rfl hv
  let M := (ContinuousLinearMap.fst ℝ Tensor3 Tensor3).prod L
  have hd : HasStrictFDerivAt chart M base :=
    (ContinuousLinearMap.fst ℝ Tensor3 Tensor3).hasStrictFDerivAt.prodMk hL
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    rintro ⟨a,b⟩ h
    obtain rfl : a = 0 := congrArg Prod.fst h
    have h' : L (0,b) = 0 := congrArg Prod.snd h
    exact Prod.ext rfl (no_kernel b ((he _).symm.trans h'))
  have sur : M.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (show Function.Injective M.toLinearMap from inj))
  rw [← hb,← hd.map_nhds_eq_of_surj sur]
  exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun p => ⟨p,rfl⟩)

end
end ThreeGatesForRealThreeQubitConversion
