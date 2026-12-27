/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Definitions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Local gates, changes of coordinates and circuit reversal -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

theorem polar (x y : ℝ) : ∃ t : ℝ, √(x^2+y^2) * cos t = x ∧ √(x^2+y^2) * sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have h : ‖z‖ = √(x^2+y^2) := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z,sq]
  rw [← h]
  exact ⟨z.arg, Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

theorem circle (x y : ℝ) (h : x^2+y^2=1) : ∃ t : ℝ, cos t = x ∧ sin t = y := by
  simpa [h] using polar x y

@[simp] theorem rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

theorem rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, mul_apply, cos_add, sin_add] <;> ring

@[simp] theorem bit_one (i : Fin 3) (x : Tensor3) : onBit i 1 x = x := by
  funext b
  simp only [onBit, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  fin_cases i <;> simp [bitAt]

theorem bit_mul (i : Fin 3) (U V : Mat2) (x : Tensor3) :
    onBit i (U * V) x = onBit i U (onBit i V x) := by
  funext b
  fin_cases i <;> simp [onBit, bitAt, mul_apply] <;> ring

theorem bit_swap {i j : Fin 3} (h : i ≠ j) (U V : Mat2) (x : Tensor3) :
    onBit i U (onBit j V x) = onBit j V (onBit i U x) := by
  funext b
  fin_cases i <;> fin_cases j <;> simp_all [onBit, bitAt] <;> ring

/-- Rotation acting on one labeled factor. -/
abbrev act (i : Fin 3) (s : ℝ) := onBit i (rot s)

theorem act_add (i : Fin 3) (s t : ℝ) (x : Tensor3) :
    act i (s+t) x = act i s (act i t x) := by rw [act,rot_add,bit_mul]

@[simp] theorem act_zero (i : Fin 3) (x : Tensor3) : act i 0 x = x := by simp [act]

theorem layer_add (s t : Fin 3 → ℝ) (x : Tensor3) :
    layer (s+t) x = layer s (layer t x) := by
  simp only [layer, Pi.add_apply, rot_add, bit_mul]
  rw [bit_swap (show (0:Fin 3) ≠ 2 by decide) (rot (s 0)) (rot (t 2)),
      bit_swap (show (1:Fin 3) ≠ 2 by decide) (rot (s 1)) (rot (t 2)),
      bit_swap (show (0:Fin 3) ≠ 1 by decide) (rot (s 0)) (rot (t 1))]

@[simp] theorem layer_zero (x : Tensor3) : layer 0 x = x := by simp [layer]

@[simp] theorem cz_twice (i : Fin 3) (x : Tensor3) : cz i (cz i x) = x := by
  funext b
  unfold cz
  split <;> simp

theorem single (i : Fin 3) (t : ℝ) (x : Tensor3) :
    layer (fun j => if j = i then t else 0) x = act i t x := by
  fin_cases i <;> simp [layer,act]

theorem layer_order (l : Line3) (t : Fin 3 → ℝ) (x : Tensor3) :
    layer t x = act (l 2) (t (l 2)) (act (l 1) (t (l 1)) (act (l 0) (t (l 0)) x)) := by
  rw [← single, ← single (l 1), ← single (l 0), ← layer_add, ← layer_add]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := l.surjective i
  fin_cases j <;> simp

theorem layer_exists (l : Line3) (a b c : ℝ) : ∃ t, ∀ x, layer t x =
    act (l 2) a (act (l 1) b (act (l 0) c x)) := by
  refine ⟨![c,b,a] ∘ l.symm, fun x => ?_⟩
  rw [layer_order l]
  simp

variable {x y z : Tensor3} {v w : List Edge3}

theorem cons_iff (e : Edge3) : ryConverts (e::w) x y ↔
    ∃ t, ryConverts w (cz e (layer t x)) y := Iff.rfl

theorem join (h : ryConverts v x y) (g : ryConverts w y z) : ryConverts (v++w) x z := by
  induction v generalizing x with
  | nil =>
    obtain ⟨a,rfl⟩ := h
    cases w with
    | nil => obtain ⟨b,rfl⟩ := g; exact ⟨b+a, layer_add ..⟩
    | cons e w =>
      obtain ⟨b,hb⟩ := cons_iff e |>.mp g
      exact (cons_iff e).mpr ⟨b+a, by rw [layer_add]; exact hb⟩
  | cons e v ih =>
    obtain ⟨a,ha⟩ := (cons_iff e).mp h
    exact (cons_iff e).mpr ⟨a, ih ha⟩

theorem backwards (h : ryConverts w x y) : ryConverts w.reverse y x := by
  induction w generalizing x with
  | nil =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨-a, by rw [← layer_add,neg_add_cancel,layer_zero]⟩
  | cons e w ih =>
    obtain ⟨a,ha⟩ := (cons_iff e).mp h
    rw [List.reverse_cons]
    refine join (ih ha) ?_
    exact ⟨0,-a, by simp [← layer_add]⟩

/-- Physical bit string associated to an ABC index. -/
def idx (l : Line3) (b : Bits) : Bits :=
  (bitAt b (l.symm 2), bitAt b (l.symm 1), bitAt b (l.symm 0))

theorem idx_read (l : Line3) (b : Bits) (i : Fin 3) :
    bitAt (idx l b) i = bitAt b (l.symm i) := by fin_cases i <;> rfl

/-- Coordinate permutation induced by an ordered labeling. -/
def reorder (l : Line3) : Equiv.Perm Bits where
  toFun := idx l
  invFun := idx l.symm
  left_inv b := by rw [idx]; simp only [idx_read,Equiv.symm_symm,Equiv.symm_apply_apply]; rfl
  right_inv b := by rw [idx]; simp only [idx_read,Equiv.symm_symm,Equiv.apply_symm_apply]; rfl

/-- Read a physical state as a function of the three ABC bits. -/
def readABC (l : Line3) (x : Tensor3) : Tensor3 := x ∘ idx l

theorem read_inj (l : Line3) : Function.Injective (readABC l) := by
  intro x y h
  funext b
  obtain ⟨a,rfl⟩ := (reorder l).surjective b
  exact congrFun h a

/-- Replace one labeled bit, as in the sum defining the single-factor action. -/
def replaceBit (b : Bits) (i : Fin 3) (j : Fin 2) : Bits :=
  (if i=2 then j else b.1, if i=1 then j else b.2.1, if i=0 then j else b.2.2)

theorem read_bit (l : Line3) (i : Fin 3) (U : Mat2) (x : Tensor3) :
    readABC l (onBit (l i) U x) = onBit i U (readABC l x) := by
  have h (b : Bits) (k i : Fin 3) (j : Fin 2) :
      bitAt (replaceBit b i j) k = if i=k then j else bitAt b k := by
    fin_cases i <;> fin_cases k <;> simp [replaceBit,bitAt]
  funext b
  change (∑ j, U (bitAt (idx l b) (l i)) j * x (replaceBit (idx l b) (l i) j)) =
    ∑ j, U (bitAt b i) j * x (idx l (replaceBit b i j))
  simp only [idx_read,Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he : replaceBit (idx l b) (l i) j = idx l (replaceBit b i j) := by
    simp only [idx,h, l.eq_symm_apply]
    rfl
  rw [he]

theorem read_cz (l : Line3) (i : Edge3) (x : Tensor3) :
    readABC l (cz (l i) x) = cz i (readABC l x) := by
  have pair (i : Fin 3) (b : Bits) :
      (bitAt b (i+1) = 1 ∧ bitAt b (i+2) = 1) ↔ ∀ j, j ≠ i → bitAt b j = 1 := by
    fin_cases i <;> simp [Fin.forall_fin_succ,bitAt]; tauto
  funext b
  simp only [readABC,Function.comp_apply,cz,pair]
  apply if_congr _ rfl rfl
  rw [← l.forall_congr_right]
  simp [idx_read]

end
end ThreeGatesForRealThreeQubitConversion
