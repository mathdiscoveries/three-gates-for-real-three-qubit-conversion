/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Eliminate
public import ThreeGatesForRealThreeQubitConversion.Gates

/-! # Polynomial sign determination of reachability for every fixed word -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

/-- A tensor whose entries are rational polynomials in the parameters. -/
def PolyState {σ : Type} (x : (σ → ℝ) → Tensor3) := ∀ i, Poly (fun z => x z i)

/-- A relation determined by finitely many polynomial signs under every polynomial substitution. -/
def Stable (F : Tensor3 → Tensor3 → Prop) :=
  ∀ (σ : Type) (x y : (σ → ℝ) → Tensor3), PolyState x → PolyState y → Obs (fun z => F (x z) (y z))

theorem eq_stable : Stable Eq := by
  intro σ x y hx hy
  apply (obs_forall (fun i z => x z i = y z i) (fun i => (hx i).eq (hy i))).of_eq
  exact fun z => propext funext_iff.symm

theorem cz_stable (F : Tensor3 → Tensor3 → Prop) (h : Stable F) (e : Edge3) :
    Stable (fun x y => F (cz e x) y) := by
  intro σ x y hx hy
  apply h σ (fun z => cz e (x z)) y _ hy
  intro i
  unfold cz
  by_cases g : bitAt i (e+1)=1 ∧ bitAt i (e+2)=1
  · simp only [g]; exact (hx i).neg
  · simp only [ite_eq_right g]; exact hx i

theorem rotate_stable (F : Tensor3 → Tensor3 → Prop) (h : Stable F) (i : Fin 3) :
    Stable (fun x y => ∃ t, F (act i t x) y) := by
  intro σ x y hx hy
  let c (z : Option (Option σ) → ℝ) := z (some none)
  let s (z : Option (Option σ) → ℝ) := z none
  let X (z : Option (Option σ) → ℝ) := x (rest (rest z))
  let Y (z : Option (Option σ) → ℝ) := y (rest (rest z))
  let A (z : Option (Option σ) → ℝ) : Mat2 := !![c z,-s z;s z,c z]
  have hc : Poly c := coordPoly _
  have hs : Poly s := coordPoly _
  have hm (a b : Fin 2) : Poly (fun z => A z a b) := by
    fin_cases a <;> fin_cases b
    · exact hc
    · exact hs.neg
    · exact hs
    · exact hc
  have H : PolyState (fun z => onBit i (A z) (X z)) := by
    intro b
    simp only [onBit,Fin.sum_univ_two]
    exact ((hm _ 0).mul (hx _).lift.lift).add ((hm _ 1).mul (hx _).lift.lift)
  have E := ((hc.mul hc).add (hs.mul hs)).eq onePoly
  have G := h _ _ Y H (fun b => (hy b).lift.lift)
  apply ((E.combine G And).project.project).of_eq
  intro z
  change (∃ a b : ℝ, a*a + b*b = 1 ∧ F (onBit i !![a,-b;b,a] (x z)) (y z)) =
    (∃ t, F (act i t (x z)) (y z))
  apply propext
  constructor
  · rintro ⟨a,b,e,g⟩
    obtain ⟨t,rfl,rfl⟩ := circle a b (by simpa [sq] using e)
    exact ⟨t,g⟩
  · rintro ⟨t,g⟩
    exact ⟨cos t,sin t,by simpa [sq] using cos_sq_add_sin_sq t,g⟩

theorem layer_stable (F : Tensor3 → Tensor3 → Prop) (h : Stable F) :
    Stable (fun x y => ∃ t, F (layer t x) y) := by
  intro σ x y hx hy
  have H := rotate_stable _ (rotate_stable _ (rotate_stable F h 2) 1) 0 σ x y hx hy
  apply H.of_eq
  intro z
  apply propext
  constructor
  · rintro ⟨a,b,c,g⟩
    exact ⟨![a,b,c],g⟩
  · rintro ⟨t,g⟩
    exact ⟨t 0,t 1,t 2,g⟩

theorem word_stable (w : List Edge3) : Stable (ryConverts w) := by
  induction w with
  | nil => exact layer_stable _ eq_stable
  | cons e w ih => exact layer_stable _ (cz_stable _ ih e)

end QE
end
end ThreeGatesForRealThreeQubitConversion
