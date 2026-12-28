module

public import Planar.InteriorProof.SeedSchedule

/-! # Vorticity energy comparison on a sufficiently short free leg -/
@[expose] public noncomputable section
namespace Planar.Interior.Seed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
set_option maxHeartbeats 1600000

/-- A subdivision with small integrated convection coefficient permits
an elementary first-exit proof of the exponential bound on each leg. -/
theorem local_comparison (hT : 0 ≤ T) {z : ℝ → Scalar Ω} {G A : ℝ → H Ω}
    (hw : WeakFlux T z A) (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 τ) (hd : MemLp G 2 τ) (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (G t))
    {f g : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T)) (hj : IntegrableOn g (Icc 0 T))
    (hf : ∀ t, 0 ≤ f t) (hj' : ∀ t, 0 ≤ g t)
    (hp : ∀ᵐ t ∂τ, 2 * ⟪G t,A t⟫_ℝ ≤ g t * ‖z t‖^2 + f t)
    {D R : ℝ} (hD : (∫ t in (0:ℝ)..T, g t) ≤ D) (hsmall : D ≤ 1/2)
    (hR : (∫ t in (0:ℝ)..T, f t) ≤ R) :
    ‖z T‖^2 ≤ Real.exp (2*D) * (‖z 0‖^2 + R) := by
  have hD₀ := (intervalIntegral.integral_nonneg hT (fun t _ => hj' t)).trans hD
  have hR₀ := (intervalIntegral.integral_nonneg hT (fun t _ => hf t)).trans hR
  by_contra! h
  have hr : 0 < ‖z T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (by
    intro he
    rw [he,zero_pow (by decide)] at h
    exact (not_lt.mpr (by positivity)) h))
  have hb : 1 ≤ (1-D) * Real.exp (2*D) := by
    have hp := Real.add_one_le_exp (2*D)
    have hd₀ : 0 ≤ 1-D := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hp hd₀)
    nlinarith
  have h' := lt_of_le_of_lt (le_mul_of_one_le_left
    (show 0 ≤ ‖z 0‖^2 + R by positivity) hb)
    (show (1-D)*Real.exp (2*D)*(‖z 0‖^2 + R) < (1-D)*‖z T‖^2 by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left h (by linarith))
  have hif := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hi
  have hig := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hj
  apply lt_irrefl ‖z T‖
  refine barrier hw hz ha hd hg ⟨le_rfl,hT⟩ hr
    ((hj.mul_const (‖z T‖^2)).add hi) (fun t => add_nonneg
      (mul_nonneg (hj' t) (sq_nonneg _)) (hf t)) ?_ ?_
  · filter_upwards [hp] with t ht hm
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hm 2) (hj' t)) _)
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hig.mul_const _) hif,
      intervalIntegral.integral_mul_const]
    linarith only [h',hR,mul_le_mul_of_nonneg_right hD (sq_nonneg ‖z T‖)]


/-- A free variational solution tracks a reference path once the
instantaneous power inequality has been checked on the spatial jets.
The integrals and the reference motion can be in elapsed time. -/
theorem reference_comparison (dom : Domain Ω Γ) (hν : 0 < ν)
    (hT : 0 < T) (hF : MemLp F 2 τ)
    {u v m n : X Ω} {z : ℝ → Scalar Ω} {G A : ℝ → H Ω}
    (h₀ : z 0 = curl Ω m) (h₁ : z T = curl Ω n)
    (hw : WeakFlux T z A) (hz : ContinuousOn z (Icc 0 T))
    (ha : MemLp A 2 τ) (hd : MemLp G 2 τ) (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (G t))
    {f g : ℝ → ℝ} (hi : IntegrableOn f (Icc 0 T)) (hj : IntegrableOn g (Icc 0 T))
    (hf : ∀ t, 0 ≤ f t) (hj' : ∀ t, 0 ≤ g t)
    (hp : ∀ᵐ t ∂τ, ∀ (y : X Ω) (Q : H Ω), DirichletGraph (curl Ω y) Q →
      2 * ⟪Q - G t,curlFlux ν y Q (F t) - A t⟫_ℝ ≤
        g t * ‖curl Ω y - z t‖^2 + f t)
    {D R : ℝ} (hD : (∫ t in (0:ℝ)..T, g t) ≤ D) (hsmall : D ≤ 1/2)
    (hR : (∫ t in (0:ℝ)..T, f t) ≤ R)
    (a : EnergyVelocity Ω ν T (val Ω u) F) (hv : val Ω v = a.U T) :
    dist (curl Ω v) (curl Ω n) ^ 2 ≤ Real.exp (2*D) *
      (dist (curl Ω u) (curl Ω m) ^ 2 + R) := by
  obtain ⟨p⟩ := dom.strong_evolution hν T hT u F hF a
  have he := p.equation.sub hw p.flux ha
  have hgrad : ∀ᵐ t ∂τ, DirichletGraph ((p.z-z) t) ((p.G-G) t) := by
    filter_upwards [p.gradient,hg] with t ht hs using ht.sub hs
  rw [dist_eq_norm,dist_eq_norm,p.value T ⟨hT.le,le_rfl⟩ v hv,
    p.value 0 ⟨le_rfl,hT.le⟩ u a.initial.symm,← h₁,← h₀]
  refine local_comparison hT.le he (p.continuous.sub hz) (p.flux.sub ha)
    (p.dissipation.sub hd) hgrad hi hj hf hj' ?_ hD hsmall hR
  filter_upwards [hp,p.agrees,p.gradient] with t ht he' hq
  simp only [Pi.sub_apply,he']
  rw [he'] at hq
  exact ht _ _ hq

end Planar.Interior.Seed
