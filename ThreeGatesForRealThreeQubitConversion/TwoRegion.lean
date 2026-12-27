/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeGatesForRealThreeQubitConversion.OpenMap
public import ThreeGatesForRealThreeQubitConversion.Short

/-! # A neighborhood of pairs of unrestricted cost two -/

@[expose] public section

namespace ThreeGatesForRealThreeQubitConversion
noncomputable section
open Matrix Real
set_option maxHeartbeats 1600000

open Filter Topology

/-- A signed real multiple of an exact circuit output. -/
def ray (w : List Edge3) (x z : Tensor3) :=
  ∃ y : Tensor3, ∃ r : ℝ, ryConverts w x y ∧ z = r • y

theorem ray.step {w : List Edge3} {x z : Tensor3} (h : ray w x z) (i : Fin 3) (t : ℝ) :
    ray w x (z + t • turn i z) := by
  obtain ⟨y,r,g,rfl⟩ := h
  obtain ⟨s,hc,hs⟩ := polar 1 t
  refine ⟨act i s y, r * √(1^2+t^2),local_after g ⟨_,single ..⟩,?_⟩
  have he : rot s = cos s • (1 : Mat2) + sin s • J := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [rot,J]
  rw [map_smul,turn_apply,act,he,bit_linear,bit_one,smul_add,← mul_smul,← mul_smul,← mul_smul,
    mul_assoc,mul_assoc,hc,hs,mul_one,mul_comm r t]

theorem ray.gate {w : List Edge3} {x z : Tensor3} (h : ray w x z) (e : Edge3) :
    ray (w++[e]) x (cz e z) := by
  obtain ⟨y,r,g,rfl⟩ := h
  refine ⟨cz e y,r,join g ⟨0,0,by simp⟩,?_⟩
  exact map_smul (flipCZ e) r y

theorem ray_chart (p : Input) : ray [0,2] p.1 (path10 p) := by
  have h : ray [] p.1 (path1 p) :=
    ⟨p.1,1+p.2 (control 0),⟨0,layer_zero _⟩,by simp [path1,path0,stepMap,add_smul]⟩
  exact ((((((((h.step 0 _).step 1 _).step 2 _).gate 0).step 1 _).step 2 _).gate 2).step 0 _).step 1 _

theorem ray_exact (x y : RealUnit3) {w : List Edge3} (h : ray w x y) : ryConverts w x y := by
  obtain ⟨z,r,g,hz⟩ := h
  have dot : z ⬝ᵥ z = 1 := by
    have aux (v : List Edge3) (a b : Tensor3) (k : ryConverts v a b) : b ⬝ᵥ b = a ⬝ᵥ a := by
      induction v generalizing a with
      | nil => obtain ⟨t,rfl⟩ := k; exact layer_dot ..
      | cons e v ih =>
        obtain ⟨t,ht⟩ := (cons_iff e).mp k
        rw [ih _ ht,cz_dot,layer_dot]
    exact (aux w _ _ g).trans (unit_dot x)
  have h1 := unit_dot y
  rw [hz,smul_dotProduct,dotProduct_smul,dot,smul_eq_mul,smul_eq_mul,mul_one,← sq] at h1
  rw [hz]
  rcases sq_eq_one_iff.mp h1 with rfl|rfl
  · simpa using g
  rw [neg_smul,one_smul]
  refine local_after g ⟨fun j => if j=2 then π else 0,?_⟩
  rw [single]
  funext ⟨i,j,k⟩
  fin_cases i <;> simp [act,onBit,rot,bitAt]

/-- Squared length of the Z,X expectation vector on the given label. -/
def gapSq (i : Fin 3) (x : Tensor3) :=
  (x ⬝ᵥ onBit i (spin 0) x)^2 + (x ⬝ᵥ onBit i (spin 1) x)^2

theorem gap_ne (i : Fin 3) : gapSq i sampleX ≠ gapSq i sampleY := by
  fin_cases i <;>
    norm_num [gapSq,sampleY,cz,sampleX,dotProduct,Fintype.sum_prod_type,onBit,spin,bitAt] <;>
    field_simp <;> norm_num

theorem gap_cont (i : Fin 3) : Continuous (gapSq i) := by
  unfold gapSq dotProduct onBit
  fun_prop

theorem nearby : ∀ᶠ p : Input in 𝓝 center, p ∈ Set.range chart ∧
    ∀ i, gapSq i p.1 ≠ gapSq i p.2 := by
  apply Filter.Eventually.and chart_open
  apply eventually_all.mpr
  intro i
  have g : Continuous (fun p : Input => gapSq i p.1 - gapSq i p.2) :=
    ((gap_cont i).comp continuous_fst).sub ((gap_cont i).comp continuous_snd)
  simpa only [sub_ne_zero] using g.continuousAt.eventually_ne (x:=center) (sub_ne_zero.mpr (gap_ne i))

theorem dist_bound (x y : Tensor3) : dist x y ≤ separation x y := by
  apply (dist_pi_le_iff (sqrt_nonneg _)).mpr
  intro b
  rw [Real.dist_eq,← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => (x i-y i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b))

/-- The two specified centers are unit vectors and their pair has a whole
open sum-metric neighborhood of unrestricted cost two. -/
theorem distance_two_region :
    (∑ b, sampleX b ^ 2) = 1 ∧ (∑ b, sampleY b ^ 2) = 1 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : RealUnit3, separation x sampleX + separation y sampleY < ε →
      costIs x y 2 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [sampleX,Fintype.sum_prod_type,div_pow,Real.sq_sqrt]
  · norm_num [sampleY,cz,bitAt,sampleX,Fintype.sum_prod_type,div_pow,Real.sq_sqrt]
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨ε,hε,?_⟩
  intro x y h
  have hd : dist (x.val,y.val) center < ε := by
    rw [center,Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (le_trans (dist_bound ..)
      (le_add_of_nonneg_right (sqrt_nonneg _))) (le_trans (dist_bound ..)
      (le_add_of_nonneg_left (sqrt_nonneg _)))) h
  obtain ⟨⟨p,hp⟩,hg⟩ := hh hd
  have hr : ray [0,2] x y := by
    have g := ray_chart p
    change ray [0,2] (chart p).1 (chart p).2 at g
    rw [hp] at g
    exact g
  refine ⟨⟨[0,2],rfl,ray_exact x y hr⟩,?_⟩
  intro w hw
  by_contra! hl
  have he : ∃ l : Line3, ∀ e ∈ w, e=l 2 := by
    match w with
    | [] => exact ⟨Equiv.refl _,by simp⟩
    | [e] => obtain ⟨l,rfl⟩ := edge_line e; exact ⟨l,by simp⟩
    | _::_::_ => simp at hl
  obtain ⟨l,he⟩ := he
  apply hg (l 2)
  exact (radius_sq l _ (unit_dot x)).symm.trans ((congrArg (fun r : ℝ => r^2)
    (spectator l (unit_dot x) he hw)).trans (radius_sq l _ (unit_dot y)))

end
end ThreeGatesForRealThreeQubitConversion
