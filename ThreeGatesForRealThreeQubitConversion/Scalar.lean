/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.CircuitSigns
public import ThreeGatesForRealThreeQubitConversion.Short

/-! # Finite branch lists in the endpoint amplitudes -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open scoped Classical
/-- Endpoint and scalar indices of the branch language. -/
abbrev Vars := Option (Bool × Bits)
/-- Combine the source, target and scalar into a parameter assignment. -/
def assign (x y : Tensor3) (t : ℝ) : Vars → ℝ :=
  fun o => o.elim t (fun p => if p.1 then y p.2 else x p.2)

theorem eval_spec (p : TestPoly) (x y : Tensor3) (t : ℝ) :
    (specializeAt x y p).eval t = ev (assign x y t) p := by
  unfold specializeAt ev
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h g => simp [h,g]
  | mul_X p i h => cases i <;> simp [h,assign]

/-- Encode one exact sign by weak or strict inequalities. -/
def atomList (p : TestPoly) (s : SignType) : List (TestPoly × Bool) :=
  if s = 0 then [(p,false),(-p,false)] else if s = 1 then [(-p,true)] else [(p,true)]

/-- Truth of one branch atom at a full assignment. -/
def ok (z : Vars → ℝ) (a : TestPoly × Bool) :=
  if a.2 then ev z a.1 < 0 else ev z a.1 ≤ 0

theorem atomList_iff (p : TestPoly) (s : SignType) (z : Vars → ℝ) :
    (∀ a ∈ atomList p s, ok z a) ↔ sg (ev z p) = (s:ℝ) := by
  have hs : s=0 ∨ s=1 ∨ s= -1 := by revert s; decide
  rcases hs with rfl|rfl|rfl <;> rcases lt_trichotomy (ev z p) 0 with h|h|h <;>
    norm_num [atomList,ok,sg_neg,sg_pos,h] <;> linarith

theorem to_branches (F : (Vars → ℝ) → Prop) (h : Obs F) :
    ∃ B, ∀ x y t, passes B x y t ↔ F (assign x y t) := by
  obtain ⟨S,hS⟩ := h
  let good (s : S → SignType) := ∃ z, F z ∧ ∀ i : S, sg (ev z i.val) = (s i:ℝ)
  let branch (s : S → SignType) :=
    (Finset.univ : Finset S).toList.flatMap fun i => atomList i.val (s i)
  refine ⟨(Finset.univ.filter good).toList.map branch,?_⟩
  intro x y t
  let z := assign x y t
  have hb (s : S → SignType) :
      (∀ a ∈ branch s, ok z a) ↔ ∀ i : S, sg (ev z i.val) = (s i:ℝ) := by
    simp only [branch,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · intro g i
      exact (atomList_iff _ _ _).mp (fun a ha => g a ⟨i,ha⟩)
    · rintro g a ⟨i,h⟩
      exact (atomList_iff _ _ _).mpr (g i) a h
  unfold passes
  simp only [eval_spec,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨s,⟨w,hw,hws⟩,rfl⟩,hs⟩
    have hzs := (hb s).mp hs
    exact (hS w z fun i hi => (hws ⟨i,hi⟩).trans (hzs ⟨i,hi⟩).symm) ▸ hw
  · intro h
    let s (i : S) := SignType.sign (ev z i.val)
    exact ⟨branch s,⟨s,⟨z,h,fun i => rfl⟩,rfl⟩,(hb s).mpr (fun i => rfl)⟩

theorem word_branches (w : List Edge3) :
    ∃ B, ∀ x y t, passes B x y t ↔ ryConverts w x y := by
  let X (z : Vars → ℝ) : Tensor3 := fun i => z (some (false,i))
  let Y (z : Vars → ℝ) : Tensor3 := fun i => z (some (true,i))
  exact to_branches _ (word_stable w Vars X Y (fun i => coordPoly _) (fun i => coordPoly _))

end QE

/-- Uniform branch lists for the four short-word tests. The reduction by
polynomial sign projection also eliminates the optional last scalar. -/
theorem scalar_reduction (l : Line3) :
    ∃ B₀ B₁ B₂ B₃ : Branches, ∀ x y : RealUnit3,
      (zeroTest x y ↔ passes B₀ x y 0) ∧
      (oneTest l x y ↔ passes B₁ x y 0) ∧
      (radius l x = radius l y ↔ passes B₂ x y 0) ∧
      ((∀ k : Line3, radius k x ≠ radius k y) →
        (distinctTest l x y ↔ ∃ t : ℝ, passes B₃ x y t)) := by
  obtain ⟨a,ha⟩ := QE.word_branches []
  obtain ⟨b,hb⟩ := QE.word_branches [l 2]
  obtain ⟨c,hc⟩ := QE.word_branches [l 2,l 2]
  obtain ⟨d,hd⟩ := QE.word_branches [l 0,l 2]
  refine ⟨a,b,c,d,fun x y => ?_⟩
  rw [ha,hb,hc,zero_criterion,(one_criterion ..).1,(two_criteria ..).1]
  simp only [hd,(two_criteria l x y).2,exists_const,true_and,iff_self,implies_true]

end
end ThreeGatesForRealThreeQubitConversion
