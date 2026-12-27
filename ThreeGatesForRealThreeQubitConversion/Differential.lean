/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Region
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The differential of the two-gate preparation map with variable input -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open ContinuousLinearMap Filter Topology
/-- A variable source paired with eight real parameters indexed by bit triples. -/
abbrev Input := Tensor3 × Tensor3
/-- The sample source with zero parameters. -/
def base : Input := (sampleX,0)

/-- Infinitesimal single-factor rotation as a continuous linear map. -/
def turn (i : Fin 3) : Tensor3 →L[ℝ] Tensor3 :=
  LinearMap.toContinuousLinearMap {
    toFun := onBit i J
    map_add' := by
      intro x y
      funext b
      simp [onBit]
      ring
    map_smul' := by
      intro s x
      funext b
      simp [onBit]
      ring }

/-- Controlled Z as a continuous linear map. -/
def flipCZ (i : Fin 3) : Tensor3 →L[ℝ] Tensor3 :=
  LinearMap.toContinuousLinearMap {
    toFun := cz i
    map_add' := by
      intro x y
      funext b
      simp [cz]
      split <;> ring
    map_smul' := by
      intro s x
      funext b
      simp [cz]
      }

/-- Add a parameter times the current state's image under a fixed linear map. -/
def stepMap (L : Tensor3 →L[ℝ] Tensor3) (b : Bits) (f : Input → Tensor3) (p : Input) :=
  f p + p.2 b • L (f p)

/-- Value and strict derivative of a tensor-valued map at the base point. -/
def atBase (f : Input → Tensor3) (x : Tensor3) (g : Input → Tensor3) : Prop :=
  f base = x ∧ ∃ L : Input →L[ℝ] Tensor3, HasStrictFDerivAt f L base ∧ ∀ p, L p = g p

theorem base_start : atBase Prod.fst sampleX Prod.fst :=
  ⟨rfl,fst ℝ Tensor3 Tensor3,(fst ℝ Tensor3 Tensor3).hasStrictFDerivAt,fun _ => rfl⟩

theorem atBase.step {f g : Input → Tensor3} {x : Tensor3} (h : atBase f x g)
    (A : Tensor3 →L[ℝ] Tensor3) (b : Bits) :
    atBase (stepMap A b f) x (fun p => g p + p.2 b • A x) := by
  obtain ⟨h0,L,hL,he⟩ := h
  refine ⟨by simp [stepMap,h0,show base.2 = 0 from rfl],?_⟩
  let B : Input →L[ℝ] ℝ := (proj b).comp (snd ℝ Tensor3 Tensor3)
  have hb : HasStrictFDerivAt (fun p : Input => p.2 b) B base := B.hasStrictFDerivAt
  have ha := A.hasStrictFDerivAt.comp base hL
  refine ⟨_,hL.add (hb.smul ha),fun p => ?_⟩
  simp [he,h0,B,show base.2 = 0 from rfl]

theorem atBase.flip {f g : Input → Tensor3} {x : Tensor3} (h : atBase f x g) (e : Edge3) :
    atBase (cz e ∘ f) (cz e x) (cz e ∘ g) := by
  obtain ⟨h0,L,hL,he⟩ := h
  refine ⟨by rw [Function.comp_apply,h0],_,(flipCZ e).hasStrictFDerivAt.comp base hL,fun p => ?_⟩
  rw [ContinuousLinearMap.comp_apply,he]
  rfl

/-- Binary indexing of the radial parameter followed by the seven angular parameters. -/
def control (n : Fin 8) : Bits := (finProdFinEquiv.symm n : Fin 2 × Fin 4).map id finProdFinEquiv.symm

/-- Scaled circuit stage 0 (source). -/
def path0 : Input → Tensor3 := Prod.fst
/-- Linear variation at zero parameters through stage 0. -/
def deriv0 : Input → Tensor3 := Prod.fst

/-- Scaled circuit stage 1 (radial scaling). -/
def path1 := stepMap (ContinuousLinearMap.id ℝ Tensor3) (control 0) path0
/-- Linear variation at zero parameters through stage 1. -/
def deriv1 : Input → Tensor3 := fun p => deriv0 p + p.2 (control 0) • (ContinuousLinearMap.id ℝ Tensor3) sampleX
theorem path1_diff : atBase path1 sampleX deriv1 := base_start.step (ContinuousLinearMap.id ℝ Tensor3) (control 0)

/-- Scaled circuit stage 2 (rotation on 0). -/
def path2 := stepMap (turn 0) (control 1) path1
/-- Linear variation at zero parameters through stage 2. -/
def deriv2 : Input → Tensor3 := fun p => deriv1 p + p.2 (control 1) • (turn 0) sampleX
theorem path2_diff : atBase path2 sampleX deriv2 := path1_diff.step (turn 0) (control 1)

/-- Scaled circuit stage 3 (rotation on 1). -/
def path3 := stepMap (turn 1) (control 2) path2
/-- Linear variation at zero parameters through stage 3. -/
def deriv3 : Input → Tensor3 := fun p => deriv2 p + p.2 (control 2) • (turn 1) sampleX
theorem path3_diff : atBase path3 sampleX deriv3 := path2_diff.step (turn 1) (control 2)

/-- Scaled circuit stage 4 (rotation on 2). -/
def path4 := stepMap (turn 2) (control 3) path3
/-- Linear variation at zero parameters through stage 4. -/
def deriv4 : Input → Tensor3 := fun p => deriv3 p + p.2 (control 3) • (turn 2) sampleX
theorem path4_diff : atBase path4 sampleX deriv4 := path3_diff.step (turn 2) (control 3)

/-- Scaled circuit stage 5 (CZ on 21). -/
def path5 := cz 0 ∘ path4
/-- Linear variation at zero parameters through stage 5. -/
def deriv5 : Input → Tensor3 := cz 0 ∘ deriv4
theorem path5_diff : atBase path5 (cz 0 sampleX) deriv5 := path4_diff.flip 0

/-- Scaled circuit stage 6 (rotation on 1). -/
def path6 := stepMap (turn 1) (control 4) path5
/-- Linear variation at zero parameters through stage 6. -/
def deriv6 : Input → Tensor3 := fun p => deriv5 p + p.2 (control 4) • (turn 1) (cz 0 sampleX)
theorem path6_diff : atBase path6 (cz 0 sampleX) deriv6 := path5_diff.step (turn 1) (control 4)

/-- Scaled circuit stage 7 (rotation on 2). -/
def path7 := stepMap (turn 2) (control 5) path6
/-- Linear variation at zero parameters through stage 7. -/
def deriv7 : Input → Tensor3 := fun p => deriv6 p + p.2 (control 5) • (turn 2) (cz 0 sampleX)
theorem path7_diff : atBase path7 (cz 0 sampleX) deriv7 := path6_diff.step (turn 2) (control 5)

/-- Scaled circuit stage 8 (CZ on 10). -/
def path8 := cz 2 ∘ path7
/-- Linear variation at zero parameters through stage 8. -/
def deriv8 : Input → Tensor3 := cz 2 ∘ deriv7
theorem path8_diff : atBase path8 (cz 2 (cz 0 sampleX)) deriv8 := path7_diff.flip 2

/-- Scaled circuit stage 9 (rotation on 0). -/
def path9 := stepMap (turn 0) (control 6) path8
/-- Linear variation at zero parameters through stage 9. -/
def deriv9 : Input → Tensor3 := fun p => deriv8 p + p.2 (control 6) • (turn 0) (cz 2 (cz 0 sampleX))
theorem path9_diff : atBase path9 (cz 2 (cz 0 sampleX)) deriv9 := path8_diff.step (turn 0) (control 6)

/-- Scaled circuit stage 10 (rotation on 1). -/
def path10 := stepMap (turn 1) (control 7) path9
/-- Linear variation at zero parameters through stage 10. -/
def deriv10 : Input → Tensor3 := fun p => deriv9 p + p.2 (control 7) • (turn 1) (cz 2 (cz 0 sampleX))
theorem path10_diff : atBase path10 (cz 2 (cz 0 sampleX)) deriv10 := path9_diff.step (turn 1) (control 7)

end
end ThreeGatesForRealThreeQubitConversion
