/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Query

/-! # Counting prescribed sign patterns at roots by signed sums -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

variable {σ β ι : Type}

theorem obs_all {S : Finset ι} (f : ι → (σ → ℝ) → β) (h : ∀ i ∈ S, Obs (f i)) :
    ∃ T : Finset (MP σ), ∀ x y, (∀ p ∈ T, sg (ev x p) = sg (ev y p)) →
      ∀ i ∈ S, f i x = f i y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨R,hR⟩ := ih fun j hj => h j (by simp [hj])
    obtain ⟨T,hT⟩ := h i (by simp)
    refine ⟨R ∪ T,?_⟩
    intro x y e j hj
    rcases Finset.mem_insert.mp hj with rfl|g
    · exact hT _ _ (fun p hp => e p (Finset.mem_union_right _ hp))
    exact hR _ _ (fun p hp => e p (Finset.mem_union_left _ hp)) j g

theorem obs_exists [Fintype ι] (f : ι → (σ → ℝ) → Prop) (h : ∀ i, Obs (f i)) :
    Obs (fun x => ∃ i, f i x) := by
  obtain ⟨T,hT⟩ := obs_all (S:=Finset.univ) f (fun i _ => h i)
  exact ⟨T,fun x y e => propext (exists_congr fun i => iff_of_eq (hT x y e i (by simp)))⟩

theorem obs_forall [Fintype ι] (f : ι → (σ → ℝ) → Prop) (h : ∀ i, Obs (f i)) :
    Obs (fun x => ∀ i, f i x) := by
  obtain ⟨T,hT⟩ := obs_all (S:=Finset.univ) f (fun i _ => h i)
  exact ⟨T,fun x y e => propext (forall_congr' fun i => iff_of_eq (hT x y e i (by simp)))⟩

/-- Indicator of a specified sign. -/
def flag (a : SignType) (z : ℝ) : ℝ := if z = (a:ℝ) then 1 else 0

theorem flag_poly (a : SignType) :
    ∃ c b d : ℝ, ∀ x, flag a (sg x) = c + b * sg x + d * (sg x * sg x) := by
  have H : a=0 ∨ a=1 ∨ a= -1 := by revert a; decide
  rcases H with rfl|rfl|rfl
  · refine ⟨1,0,-1,fun x => ?_⟩
    rcases lt_trichotomy x 0 with h|h|h <;> norm_num [flag,h,sg_neg,sg_pos]
  · refine ⟨0,1/2,1/2,fun x => ?_⟩
    rcases lt_trichotomy x 0 with h|h|h <;> norm_num [flag,h,sg_neg,sg_pos]
  · refine ⟨0,-1/2,1/2,fun x => ?_⟩
    rcases lt_trichotomy x 0 with h|h|h <;> norm_num [flag,h,sg_neg,sg_pos]

/-- Sum of signs of q over distinct roots of p satisfying the indexed sign conditions. -/
def count (p : Param σ) (f : ι → Param σ) (a : ι → SignType) (S : Finset ι)
    (q : Param σ) (x : σ → ℝ) :=
  ∑ t ∈ (spec p x).roots.toFinset, val (spec q x) t *
    ∏ i ∈ S, flag (a i) (val (spec (f i) x) t)

theorem obs_count (p : Param σ) (f : ι → Param σ) (a : ι → SignType) (S : Finset ι)
    (q : Param σ) : Obs (count p f a S q) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    refine ((observe_index p (derivative p*q)).map (fun z => z/2)).of_eq ?_
    intro x
    simp [count,query,spec]
  | @insert i S hi ih =>
    obtain ⟨c,b,d,h⟩ := flag_poly (a i)
    refine ((ih q).combine ((ih (q*f i)).pair (ih (q*f i*f i)))
      (fun s t => c*s + b*t.1 + d*t.2)).of_eq ?_
    intro x
    unfold count
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_insert hi]
    simp only [val,spec,Polynomial.map_mul,eval_mul,sg_mul,h]
    ring

/-- The point t satisfies the prescribed signs after parameter specialization. -/
def realizes (f : ι → Param σ) (a : ι → SignType) (x : σ → ℝ) (t : ℝ) :=
  ∀ i, val (spec (f i) x) t = (a i:ℝ)

theorem obs_root [Fintype ι] (p : Param σ) (f : ι → Param σ) (a : ι → SignType) :
    Obs (fun x => ∃ t ∈ (spec p x).roots.toFinset, realizes f a x t) := by
  refine ((obs_count p f a Finset.univ 1).map (fun z => z ≠ 0)).of_eq ?_
  intro x
  apply propext
  have he (t : ℝ) :
      val (spec (1:Param σ) x) t * (∏ i, flag (a i) (val (spec (f i) x) t)) =
        if realizes f a x t then 1 else 0 := by
    rw [show val (spec (1:Param σ) x) t = 1 by simp [val,spec,sg_pos],one_mul]
    split
    · next h => exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
    · next h =>
        unfold realizes at h
        push Not at h
        obtain ⟨i,hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  unfold count
  simp_rw [he,← Finset.sum_filter]
  simp [and_assoc,exists_and_left]

end QE
end
end ThreeGatesForRealThreeQubitConversion
