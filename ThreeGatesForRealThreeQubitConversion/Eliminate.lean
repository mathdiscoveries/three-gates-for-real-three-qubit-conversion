/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Projection

/-! # Eliminating one real variable and lifting polynomial families -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

variable {σ : Type}

/-- Assign the new coordinate to t and keep the old coordinates. -/
def extend (x : σ → ℝ) (t : ℝ) (i : Option σ) : ℝ := i.elim t x

/-- Separate out the variable indexed by none. -/
def expandLast (p : MP (Option σ)) : Param σ :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun o => o.elim Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i))) p

theorem expand_eval (p : MP (Option σ)) (x : σ → ℝ) (t : ℝ) :
    (spec (expandLast p) x).eval t = ev (extend x t) p := by
  unfold spec expandLast ev
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h g => simp [h,g]
  | mul_X p i h => cases i <;> simp [h,extend]

theorem Obs.project {F : (Option σ → ℝ) → Prop} (h : Obs F) :
    Obs (fun x => ∃ t, F (extend x t)) := by
  obtain ⟨S,hS⟩ := h
  let f : S → Param σ := fun p => expandLast p.val
  obtain ⟨T,hT⟩ := obs_all (S:=Finset.univ)
    (fun a : S → SignType => fun x => ∃ t, realizes f a x t)
    (fun a _ => observe_realizes f a)
  have move (x y : σ → ℝ) (e : ∀ p ∈ T, sg (ev x p) = sg (ev y p)) (t : ℝ)
      (ht : F (extend x t)) : ∃ s, F (extend y s) := by
    let a (i : S) := SignType.sign (ev (extend x t) i.val)
    have he : ∃ s, realizes f a y s := by
      rw [← hT x y e a (Finset.mem_univ _)]
      refine ⟨t,fun i => ?_⟩
      rw [val,show f i = expandLast i.val from rfl,expand_eval]
      rfl
    obtain ⟨s,hs⟩ := he
    refine ⟨s,?_⟩
    rw [← hS (extend x t) (extend y s) ?_]
    · exact ht
    intro p hp
    have eq := hs ⟨p,hp⟩
    unfold val f at eq
    rw [expand_eval] at eq
    exact eq.symm
  exact ⟨T,fun x y e => propext ⟨fun ⟨t,g⟩ => move x y e t g,
    fun ⟨t,g⟩ => move y x (fun p hp => (e p hp).symm) t g⟩⟩

/-- A real function represented by a rational polynomial. -/
def Poly (f : (σ → ℝ) → ℝ) := ∃ p : MP σ, ∀ x, ev x p = f x

theorem coordPoly (i : σ) : Poly (fun x => x i) := ⟨MvPolynomial.X i,fun _ => by simp [ev]⟩
theorem zeroPoly : Poly (fun _ : σ → ℝ => 0) := ⟨0,fun _ => map_zero _⟩
theorem onePoly : Poly (fun _ : σ → ℝ => 1) := ⟨1,fun _ => map_one _⟩

variable {f g : (σ → ℝ) → ℝ}
theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
theorem Poly.mul (h : Poly f) (k : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩
theorem Poly.neg (h : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩
theorem Poly.eq (h : Poly f) (k : Poly g) : Obs (fun x => f x = g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ((atom (p-q)).map (· = 0)).of_eq fun x => by rw [sg_eq_zero,map_sub,hp,hq,sub_eq_zero]

/-- Restrict an extended assignment to the old coordinates. -/
def rest (x : Option σ → ℝ) (i : σ) := x (some i)
theorem Poly.lift (h : Poly f) : Poly (fun x => f (rest x)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X (some i)) p,fun x => ?_⟩
  dsimp only
  rw [← hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q h k => rw [MvPolynomial.eval₂_add,map_add,map_add,h,k]
  | mul_X p i h =>
    rw [MvPolynomial.eval₂_mul,map_mul,map_mul,h]
    simp [ev,rest]

end QE
end
end ThreeGatesForRealThreeQubitConversion
