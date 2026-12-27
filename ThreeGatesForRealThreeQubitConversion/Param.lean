/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.Index
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.EraseLead

/-! # Finite coefficient sign information for parametric polynomial division -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

namespace QE
open Polynomial Filter Topology
open scoped Classical

theorem idx_scale (p q : ℝ[X]) (c : ℝ) (hc : c ≠ 0) :
    idxSum p (C (c^2)*q) = idxSum p q := by
  apply Finset.sum_congr rfl
  intro x _
  have he : pole p (C (c^2)*q) x ↔ pole p q x := by
    constructor
    · rintro ⟨a,b,h,ha,hb⟩
      exact ⟨C (c^2)*a,b,by rw [h];ring,by simp [ha],hb⟩
    · rintro ⟨a,b,h,ha,hb⟩
      exact ⟨a,C (c^2)*b,by rw [mul_left_comm,h];ring,ha,by simp [hc,hb]⟩
  have hj : jump (p*(C (c^2)*q)) x = jump (p*q) x := by
    apply jump_congr
    exact Eventually.of_forall (fun t => by
      rw [mul_left_comm,val,val,eval_mul,eval_C,sg_mul,sg_pos (sq_pos_of_ne_zero hc),one_mul])
  simp only [loc,he,hj]

theorem idx_const (c : ℝ) (p : ℝ[X]) : idxSum (C c) p = 0 := by simp [idxSum]
theorem idx_zero (p : ℝ[X]) : idxSum p 0 = 0 := by
  have h (x : ℝ) : jump 0 x = 0 := by
    rw [jump,side_eq (a:=0) (by simp [val]),side_eq (a:=0) (by simp [val]),sub_self]
  simp [idxSum,loc,h]

variable {σ β γ δ : Type}
/-- Rational multivariate polynomials in the parameters. -/
abbrev MP (σ : Type) := MvPolynomial σ ℚ
/-- A univariate polynomial with rational polynomial coefficients in the parameters. -/
abbrev Param (σ : Type) := Polynomial (MP σ)
/-- Evaluation of rational parameter polynomials at a real assignment. -/
def ev (x : σ → ℝ) := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x
/-- Specialize the coefficients and retain the univariate indeterminate. -/
def spec (p : Param σ) (x : σ → ℝ) := p.map (ev x)

/-- Dependence on the signs of a fixed finite family of rational polynomials. -/
def Obs (f : (σ → ℝ) → β) : Prop :=
  ∃ S : Finset (MP σ), ∀ x y, (∀ p ∈ S, sg (ev x p) = sg (ev y p)) → f x = f y

theorem atom (p : MP σ) : Obs (fun x => sg (ev x p)) :=
  ⟨{p},fun _ _ h => h p (by simp)⟩
theorem constObs (c : β) : Obs (fun _ : σ → ℝ => c) := ⟨∅,fun _ _ _ => rfl⟩
theorem Obs.map {f : (σ → ℝ) → β} (h : Obs f) (g : β → γ) : Obs (fun x => g (f x)) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun x y a => congrArg g (hS x y a)⟩
theorem Obs.pair {f : (σ → ℝ) → β} {g : (σ → ℝ) → γ} (h : Obs f) (k : Obs g) :
    Obs (fun x => (f x,g x)) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := k
  exact ⟨S ∪ T,fun x y a => Prod.ext (hS x y (fun p b => a p (Finset.mem_union_left _ b)))
    (hT x y (fun p b => a p (Finset.mem_union_right _ b)))⟩
theorem Obs.combine {f : (σ → ℝ) → β} {g : (σ → ℝ) → γ} (h : Obs f) (k : Obs g)
    (F : β → γ → δ) : Obs (fun x => F (f x) (g x)) := (h.pair k).map (Function.uncurry F)

theorem Obs.of_eq {f g : (σ → ℝ) → β} (h : Obs f) (he : ∀ x, f x = g x) : Obs g :=
  funext he ▸ h

theorem sg_eq_zero (x : ℝ) : sg x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with a|a|a
  · simp [sg_neg a,a.ne]
  · simp [a]
  · simp [sg_pos a,a.ne']

theorem Obs.split {f g k : (σ → ℝ) → β} (p : MP σ) (hf : Obs f) (hg : Obs g)
    (h : ∀ x, ev x p = 0 → f x = k x) (j : ∀ x, ev x p ≠ 0 → g x = k x) : Obs k := by
  apply ((atom p).combine (hf.pair hg) (fun s z => if s=0 then z.1 else z.2)).of_eq
  intro x
  simp only [sg_eq_zero]
  split <;> [apply h; apply j] <;> assumption

theorem erase_lt {p : Param σ} (h : 0 < p.natDegree) : p.eraseLead.natDegree < p.natDegree := by
  by_cases e : p.eraseLead=0
  · simpa [e] using h
  exact lt_natDegree_of_mem_eraseLead_support (natDegree_mem_support_of_nonzero e)

theorem erase_spec {p : Param σ} {x : σ → ℝ} (h : ev x p.leadingCoeff = 0) :
    spec p.eraseLead x = spec p x := by simp [spec,← self_sub_C_mul_X_pow,h]

/-- Cancel the leading term when the numerator degree is at least the positive denominator degree, scaling by the square of the denominator leading coefficient. -/
def dropTerm (p q : Param σ) :=
  C p.leadingCoeff * (C p.leadingCoeff * q -
    (C q.leadingCoeff * X^(q.natDegree-p.natDegree))*p)

theorem drop_lt (p q : Param σ) (hp : 0 < p.natDegree) (h : p.natDegree ≤ q.natDegree) :
    (dropTerm p q).natDegree < q.natDegree := by
  have hq := hp.trans_le h
  have pn : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have qn : q ≠ 0 := ne_zero_of_natDegree_gt hq
  have a := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr pn)
  have b := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
  let A := C p.leadingCoeff * q
  let B := C q.leadingCoeff * X^(q.natDegree-p.natDegree)*p
  have nn : A ≠ 0 := mul_ne_zero a qn
  have nb : B ≠ 0 := mul_ne_zero (mul_ne_zero b (pow_ne_zero _ X_ne_zero)) pn
  have na : A.natDegree = q.natDegree := by simp [A,natDegree_mul a qn]
  have nB : B.natDegree = q.natDegree := by
    unfold B
    rw [natDegree_mul (mul_ne_zero b (pow_ne_zero _ X_ne_zero)) pn,natDegree_mul b
      (pow_ne_zero _ X_ne_zero),natDegree_C,natDegree_X_pow]
    omega
  have de : A.degree = B.degree := by rw [degree_eq_natDegree nn,degree_eq_natDegree nb,na,nB]
  have le : A.leadingCoeff = B.leadingCoeff := by unfold A B; rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,leadingCoeff_X_pow,mul_one,mul_comm]
  have lt := degree_sub_lt_left de nn le
  rw [degree_eq_natDegree nn,na] at lt
  unfold dropTerm
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  by_cases e : A-B=0
  · change (A-B).natDegree < _
    simpa [e] using hq
  exact (natDegree_lt_iff_degree_lt e).mpr lt

theorem drop_spec (p q : Param σ) (x : σ → ℝ) (h : ev x p.leadingCoeff ≠ 0) :
    idxSum (spec p x) (spec (dropTerm p q) x) = idxSum (spec p x) (spec q x) := by
  have hn : spec p x ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [spec,leadingCoeff_map_of_leadingCoeff_ne_zero _ h]; exact h)
  rw [← idx_scale (spec p x) (spec q x) _ h,
    ← idx_add _ (C ((ev x p.leadingCoeff)^2)*spec q x) (-(C (ev x p.leadingCoeff)*C (ev x q.leadingCoeff)*X^(q.natDegree-p.natDegree))) hn]
  congr 1
  simp [dropTerm,spec]
  ring

end QE
end
end ThreeGatesForRealThreeQubitConversion
