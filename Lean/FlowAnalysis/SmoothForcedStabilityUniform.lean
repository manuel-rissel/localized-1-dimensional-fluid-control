module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothForcedStability
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

/-!
# Uniform stability and Cauchy convergence for smooth forced curves

The estimates retain the actual initial and forcing errors, uniformly over
a closed finite interval. A uniform H3 bound of the comparison velocities
supplies the needed gradient bound. The last theorem is the resulting
uniform-Cauchy criterion for Galerkin approximations with vanishing residuals.
-/

noncomputable section

namespace FlowAnalysis.SmoothForcedStability

open Set Filter RealSmoothSobolev TorusSobolev TorusFourier
open PhysicalStress PhysicalControlReachability PhysicalEnergy
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem curve_energy_le_uniform {ν T D δ : ℝ} (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (u v f g : ℝ → SmoothField) (S : Finset ℝ)
    (huc : ContinuousOn (fun t => realize 0 (u t)) (Icc 0 T))
    (hvc : ContinuousOn (fun t => realize 0 (v t)) (Icc 0 T))
    (hud : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hvd : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt
      (fun q => realize 0 (u q)) (rhs 0 ν (u t) (f t)) t)
    (hve : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt
      (fun q => realize 0 (v q)) (rhs 0 ν (v t) (g t)) t)
    (hgrad : ∀ t ∈ Ioo 0 T, t ∉ S → derivativeBound (v t : Plane → Plane) ≤ D)
    (hforce : ∀ t ∈ Ioo 0 T, t ∉ S → ‖(realize 0 (f t - g t)).val‖ ≤ δ) :
    ∀ t ∈ Icc 0 T, differenceEnergy u v t ≤
      Real.exp ((4 * D + 1) * T) * (differenceEnergy u v 0 + δ ^ 2 * T) := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have h := curve_energy_le hν ht.1 hD u v f g S (huc.mono hsub) (hvc.mono hsub)
    (fun q hq hs => hud q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hvd q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hue q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hve q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hgrad q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
    (fun q hq hs => hforce q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs)
  rw [sub_zero] at h
  apply h.trans
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg δ))
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg δ) ht.1)
  · exact (Real.exp_pos _).le

def h3GradientBound (M : ℝ) : ℝ := (4 * Real.pi * SobolevProduct.embeddingConstant) * M

theorem h3GradientBound_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ h3GradientBound M :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) SobolevProduct.embeddingConstant_nonneg) hM

/-- Uniform actual L2 norm comparison in terms of an H3 bound, the initial
L2 error `ε`, and the actual forcing error `δ`. -/
theorem curve_norm_le_uniform_H3 {ν T M ε δ : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (u v f g : ℝ → SmoothField) (S : Finset ℝ)
    (huc : ContinuousOn (fun t => realize 0 (u t)) (Icc 0 T))
    (hvc : ContinuousOn (fun t => realize 0 (v t)) (Icc 0 T))
    (hud : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ p, divergence (u t : Plane → Plane) p = 0)
    (hvd : ∀ t ∈ Ioo 0 T, t ∉ S → ∀ p, divergence (v t : Plane → Plane) p = 0)
    (hue : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt
      (fun q => realize 0 (u q)) (rhs 0 ν (u t) (f t)) t)
    (hve : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt
      (fun q => realize 0 (v q)) (rhs 0 ν (v t) (g t)) t)
    (hH3 : ∀ t ∈ Ioo 0 T, t ∉ S → ‖realize 3 (v t)‖ ≤ M)
    (hinitial : ‖(realize 0 (u 0)).val - (realize 0 (v 0)).val‖ ≤ ε)
    (hforce : ∀ t ∈ Ioo 0 T, t ∉ S → ‖(realize 0 (f t - g t)).val‖ ≤ δ) :
    ∀ t ∈ Icc 0 T, ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ ≤
      Real.exp (((4 * h3GradientBound M + 1) * T) / 2) * (ε + Real.sqrt T * δ) := by
  have hgrad : ∀ t ∈ Ioo 0 T, t ∉ S →
      derivativeBound (v t : Plane → Plane) ≤ h3GradientBound M := by
    intro t ht hs
    exact (PhysicalTrajectoryUniqueness.derivativeBound_le_H3 (v t)).trans
      (mul_le_mul_of_nonneg_left (hH3 t ht hs)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) SobolevProduct.embeddingConstant_nonneg))
  have h := curve_energy_le_uniform hν (h3GradientBound_nonneg hM) u v f g S
    huc hvc hud hvd hue hve hgrad hforce
  have hinit : differenceEnergy u v 0 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hinitial 2
  have hsum : ε ^ 2 + δ ^ 2 * T ≤ (ε + Real.sqrt T * δ) ^ 2 := by
    nlinarith only [Real.sq_sqrt hT, mul_nonneg hε (mul_nonneg (Real.sqrt_nonneg T) hδ)]
  have hexp : Real.exp (((4 * h3GradientBound M + 1) * T) / 2) ^ 2 =
      Real.exp ((4 * h3GradientBound M + 1) * T) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  intro t ht
  have hs : ‖(realize 0 (u t)).val - (realize 0 (v t)).val‖ ^ 2 ≤
      (Real.exp (((4 * h3GradientBound M + 1) * T) / 2) * (ε + Real.sqrt T * δ)) ^ 2 := by
    calc
      _ ≤ Real.exp ((4 * h3GradientBound M + 1) * T) *
          (differenceEnergy u v 0 + δ ^ 2 * T) := h t ht
      _ ≤ Real.exp ((4 * h3GradientBound M + 1) * T) * (ε ^ 2 + δ ^ 2 * T) :=
        mul_le_mul_of_nonneg_left (add_le_add hinit le_rfl) (Real.exp_pos _).le
      _ ≤ Real.exp ((4 * h3GradientBound M + 1) * T) * (ε + Real.sqrt T * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, hexp]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (add_nonneg hε (mul_nonneg (Real.sqrt_nonneg T) hδ)))).mp hs

/-- Uniform H3 bounds and Cauchy initial/forcing data imply uniform L2
Cauchy convergence of the actual smooth Navier–Stokes curves. In the
Galerkin application the forcing differences are the actual residual tails. -/
theorem uniform_cauchy_of_H3 {ν T M : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (u f : ℕ → ℝ → SmoothField)
    (hcont : ∀ n, ContinuousOn (fun t => realize 0 (u n t)) (Icc 0 T))
    (hdiv : ∀ n t, t ∈ Ioo 0 T → ∀ p, divergence (u n t : Plane → Plane) p = 0)
    (heq : ∀ n t, t ∈ Ioo 0 T → HasDerivAt
      (fun q => realize 0 (u n q)) (rhs 0 ν (u n t) (f n t)) t)
    (hH3 : ∀ n t, t ∈ Ioo 0 T → ‖realize 3 (u n t)‖ ≤ M)
    (hinit : CauchySeq (fun n => (realize 0 (u n 0)).val))
    (hforce : UniformCauchySeqOn (fun n t => (realize 0 (f n t)).val) atTop (Icc 0 T)) :
    UniformCauchySeqOn (fun n t => (realize 0 (u n t)).val) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let A : ℝ := Real.exp (((4 * h3GradientBound M + 1) * T) / 2)
  have hA : 0 < A := Real.exp_pos _
  let η : ℝ := ε / (2 * A * (1 + Real.sqrt T))
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.mp hinit η hη
  obtain ⟨N1, hN1⟩ := Metric.uniformCauchySeqOn_iff.mp hforce η hη
  refine ⟨max N0 N1, fun m hm n hn t ht => ?_⟩
  have hm0 : N0 ≤ m := (le_max_left _ _).trans hm
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hm1 : N1 ≤ m := (le_max_right _ _).trans hm
  have hn1 : N1 ≤ n := (le_max_right _ _).trans hn
  have hstart : ‖(realize 0 (u m 0)).val - (realize 0 (u n 0)).val‖ ≤ η := by
    simpa only [dist_eq_norm] using (hN0 m hm0 n hn0).le
  have hf : ∀ q ∈ Ioo 0 T, q ∉ (∅ : Finset ℝ) →
      ‖(realize 0 (f m q - f n q)).val‖ ≤ η := by
    intro q hq _
    rw [map_sub]
    change ‖(realize 0 (f m q)).val - (realize 0 (f n q)).val‖ ≤ η
    simpa only [dist_eq_norm] using (hN1 m hm1 n hn1 q ⟨hq.1.le, hq.2.le⟩).le
  have h := curve_norm_le_uniform_H3 hν hT hM hη.le hη.le
    (u m) (u n) (f m) (f n) ∅ (hcont m) (hcont n)
    (fun q hq _ => hdiv m q hq) (fun q hq _ => hdiv n q hq)
    (fun q hq _ => heq m q hq) (fun q hq _ => heq n q hq)
    (fun q hq _ => hH3 n q hq) hstart hf t ht
  rw [dist_eq_norm]
  apply lt_of_le_of_lt h
  change A * (η + Real.sqrt T * η) < ε
  have hid : A * (η + Real.sqrt T * η) = ε / 2 := by
    dsimp only [η]
    field_simp
  rw [hid]
  linarith

end FlowAnalysis.SmoothForcedStability
