/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Products

/-! # Universal three-edge preparation words -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem lift_layer (l : Line3) (t : Fin 3 → ℝ) :
    ∃ u, ∀ x, readABC l (layer u x) = layer t (readABC l x) := by
  obtain ⟨u,hu⟩ := layer_exists l (t 2) (t 1) (t 0)
  exact ⟨u,fun x => by rw [hu]; unfold act; rw [read_bit,read_bit,read_bit]; rfl⟩

theorem lift_word (l : Line3) (w : List Edge3) (x y : Tensor3)
    (h : ryConverts w (readABC l x) (readABC l y)) : ryConverts (w.map l) x y := by
  induction w generalizing x with
  | nil =>
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := lift_layer l t
    exact ⟨u, read_inj l ((hu _).trans ht)⟩
  | cons e w ih =>
    obtain ⟨t,ht⟩ := (cons_iff _).mp h
    obtain ⟨u,hu⟩ := lift_layer l t
    rw [List.map_cons,cons_iff]
    exact ⟨u,ih _ (by rw [read_cz,hu]; exact ht)⟩

theorem line_for {e f : Edge3} (h : e ≠ f) : ∃ l : Line3, l 0 = e ∧ l 2 = f := by
  let g := Equiv.swap 0 e
  have hg : g 0 = e := Equiv.swap_apply_left ..
  have ha : g 2 ≠ e := hg ▸ g.injective.ne (by decide : (2:Fin 3) ≠ 0)
  refine ⟨g.trans (Equiv.swap (g 2) f),?_,Equiv.swap_apply_left ..⟩
  rw [Equiv.trans_apply,hg,Equiv.swap_apply_of_ne_of_ne ha.symm h]

theorem ket_read (l : Line3) : readABC l ket000Real = ket000Real := by
  have hz : (reorder l) (0,0,0) = (0,0,0) := by
    have hb (i : Fin 3) : bitAt (0,0,0) i = 0 := by fin_cases i <;> rfl
    change idx l _ = _
    simp [idx,hb]
  funext b
  have he : idx l b = (0,0,0) ↔ b = (0,0,0) := by
    change reorder l b = _ ↔ _
    simpa only [hz] using ((reorder l).injective.eq_iff (a:=b) (b:=(0,0,0)))
  simp only [readABC,Function.comp_apply,ket000Real,he]

theorem universal_iff (e f g : Edge3) :
    (∀ y : RealUnit3, ryConverts [e,f,g] ket000Real y) ↔ e ≠ f := by
  constructor
  · rintro h rfl
    obtain ⟨s,t,u,v,hv⟩ := h ⟨_,w_unit⟩
    have hs := keep_layer e u (keep_cz e (keep_layer e t (keep_cz e (keep_layer e s (ket_sep e)))))
    obtain ⟨i,hi⟩ := after_last e g hs
    have eq := (yy_layer i v _).trans hi
    rw [hv] at eq
    change yy i wStateReal = 0 at eq
    rw [w_yy] at eq
    norm_num at eq
  · intro h y
    obtain ⟨l,he,hf⟩ := line_for h
    have H := prepare_standard (readABC l y) ((read_dot ..).trans (unit_dot y)) (l.symm g)
    rw [← ket_read l] at H
    simpa [he,hf] using lift_word l _ _ _ H

/-- Universality is determined by the first two edges. The counts include
all six orderings of the three different edges. -/
theorem preparation_words :
    let U : Set Triple := {p | ∀ y : RealUnit3,
      ryConverts [p.1, p.2.1, p.2.2] ket000Real y}
    let triangles : Set Triple := {p | p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
    (∀ p : Triple, p ∈ U ↔ p.1 ≠ p.2.1) ∧ Fintype.card Triple = 27 ∧
      U.ncard = 18 ∧ triangles ⊆ U ∧ triangles.ncard = 6 := by
  intro U triangles
  have he : U = {p : Triple | p.1 ≠ p.2.1} := Set.ext fun p => universal_iff ..
  rw [he]
  refine ⟨fun _ => Iff.rfl,by simp [Triple,Edge3],?_,fun _ h => h.1,?_⟩
  · rw [Set.ncard_eq_toFinset_card']
    decide
  · unfold triangles
    rw [Set.ncard_eq_toFinset_card']
    decide

end
end ThreeGatesForRealThreeQubitConversion
