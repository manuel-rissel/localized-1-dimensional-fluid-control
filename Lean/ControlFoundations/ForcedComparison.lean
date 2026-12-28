module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedStability
public import ControlFoundations.ForceCauchy
public import ControlFoundations.ForcedPhase

/-!
# Forced comparison at limits of smooth endpoints

The force contribution converges in the same energy estimate as the
initial and terminal state. The physical cost is
additive across adjacent time intervals even for a rough prescribed force.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForcedComparison

open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalForcedReference
open PhysicalControlReachability PhysicalPhaseSpace PhysicalStress
open Filter Set MeasureTheory ForcedStability DerivativeEnergyNorm
open PhysicalObservations
open CanonicalLinearizedProjection (Family)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

abbrev Plane := ℝ × ℝ

/-- The same derivative-energy estimate holds for the limit endpoints.
No differentiability is assumed of the limiting solution itself. -/
theorem gronwall_limit (m : ℕ) (hm : 1 ≤ m) {ν Δ M c : ℝ}
    (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (u : ℕ → Reference ν Δ) {x y : Sobolev (m:ℝ)}
    (hx : Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 x))
    (hy : Tendsto (fun n => realize m ((u n).state Δ)) atTop (𝓝 y))
    (w g : ℝ → SmoothField)
    (hw : ∀ t ∈ Icc 0 Δ, w t ∈ solenoidalFields)
    (he : ∀ t ∈ Icc 0 Δ, HasDerivAt (fun s => realize m (w s))
      (rhs m ν (w t) (g t)) t)
    (hg : Continuous (fun t => realize (m-1) (g t)))
    (hF : Tendsto (fun n => forceCost m ν *
      ∫ t in Icc 0 Δ, errorSq m (field (u n).force) g t) atTop (𝓝 c))
    (hb : ∀ t ∈ Icc 0 Δ, ‖realize (m+3) (w t)‖ ≤ M)
    (hsmall : Real.exp (rate m ν M * Δ) *
      (energyNorm m (x - realize m (w 0)) ^ 2 + c) < 1/2) :
    energyNorm m (y - realize m (w Δ)) ^ 2 ≤
      Real.exp (rate m ν M * Δ) * (energyNorm m (x - realize m (w 0)) ^ 2 + c) := by
  have h₀ : Tendsto (fun n => energyNorm m (realize m ((u n).state 0 - w 0)) ^ 2)
      atTop (𝓝 (energyNorm m (x - realize m (w 0)) ^ 2)) := by
    simp only [map_sub]
    exact (((energyNorm_continuous m).tendsto _).comp (hx.sub tendsto_const_nhds)).pow 2
  have h₁ : Tendsto (fun n => energyNorm m (realize m ((u n).state Δ - w Δ)) ^ 2)
      atTop (𝓝 (energyNorm m (y - realize m (w Δ)) ^ 2)) := by
    simp only [map_sub]
    exact (((energyNorm_continuous m).tendsto _).comp (hy.sub tendsto_const_nhds)).pow 2
  have hr := (h₀.add hF).const_mul (Real.exp (rate m ν M * Δ))
  apply le_of_tendsto_of_tendsto h₁ hr
  filter_upwards [hr.eventually (gt_mem_nhds hsmall)] with n hn
  have hc : Continuous (errorSq m (field (u n).force) g) := by
    unfold errorSq
    simp only [map_sub]
    exact (((field_contDiff (u n).force (m-1)).continuous.sub hg).norm.pow 2)
  exact gronwall_on m hm hν hM (u n).state w (field (u n).force) g ∅
    ((u n).state_continuousOn m) (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht _ => (u n).divergence t (Ioo_subset_Icc_self ht))
    (fun t ht _ => hw t (Ioo_subset_Icc_self ht))
    (fun t ht _ => (u n).hasDerivAt m t (Ioo_subset_Icc_self ht))
    (fun t ht _ => he t (Ioo_subset_Icc_self ht))
    hb hc.integrableOn_Icc (fun _ _ _ => hc.continuousAt)
    (right_mem_Icc.mpr hΔ) hn

/-- Uniform comparison with one free arc starting at a smooth field. -/
theorem free (m : ℕ) (hm : 1 ≤ m) {ν Δ M c : ℝ}
    (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (D : SmoothFreeEvolution.Data ν) (u : ℕ → Reference ν Δ)
    {x y : Sobolev (m:ℝ)}
    (hx : Tendsto (fun n => realize m ((u n).state 0)) atTop (𝓝 x))
    (hy : Tendsto (fun n => realize m ((u n).state Δ)) atTop (𝓝 y))
    (hF : Tendsto (fun n => forceCost m ν *
      ∫ t in Icc 0 Δ, ‖realize (m-1) (field (u n).force t)‖ ^ 2) atTop (𝓝 c))
    (w : SmoothField) (hw : w ∈ solenoidalFields)
    (hb : ∀ t ∈ Icc 0 Δ, ‖realize (m+3) (D.curve w t)‖ ≤ M)
    (hsmall : Real.exp (rate m ν M * Δ) *
      (energyNorm m (x - realize m w) ^ 2 + c) < 1/2) :
    energyNorm m (y - realize m (D.curve w Δ)) ^ 2 ≤
      Real.exp (rate m ν M * Δ) * (energyNorm m (x - realize m w) ^ 2 + c) := by
  have he (t : ℝ) (ht : t ∈ Icc 0 Δ) : HasDerivAt (fun s => realize m (D.curve w s))
      (rhs m ν (D.curve w t) 0) t := by
    simpa only [rhs, SmoothFreeEvolution.rhs, map_zero, zero_sub, neg_smul] using
      D.hasDerivAt w hw m t ht.1
  have h := gronwall_limit m hm hν hΔ hM u hx hy (D.curve w) (fun _ => 0)
    (fun t _ => D.divergence w hw t) he continuous_const (c := c)
    (by simpa only [errorSq,sub_zero] using hF) hb
  rw [D.initial] at h
  exact h hsmall

open Registry

/-- Strong approximation of the physical force implies convergence of
the squared costs in normalized coordinates with the full period factor. -/
theorem cost_limit (r : ℕ) {T : ℝ} {f : ℝ → L2} (hf : MemL2Hs r T f) (F : ℕ → Family)
    (hs : Tendsto (fun n => ∫ t in Icc 0 T, hsNorm r (physical (field (F n) t) - f t) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Icc 0 T, ‖realize r (field (F n) t)‖ ^ 2) atTop
      (𝓝 ((∫ t in Icc 0 T, hsNorm r (f t) ^ 2) / (period^2)^2)) := by
  obtain ⟨v,hv,he⟩ := ForceBochner.memL2Hs_iff.mp hf
  let g := fun n t => realize r (field (F n) t)
  let z := fun t => PeriodRealSobolev.normalize period_pos (r:ℝ) (v t)
  have hg : ∀ n, MemLp (g n) 2 (volume.restrict (Icc 0 T)) := by
    intro n
    have hc : Continuous (g n) := (field_contDiff (F n) r).continuous
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (hc.norm.pow 2).integrableOn_Icc
  have hz : MemLp z 2 (volume.restrict (Icc 0 T)) :=
    hv.continuousLinearMap_comp (PeriodRealSobolev.normalize period_pos (r:ℝ))
  have hd : Tendsto (fun n => ∫ t in Icc 0 T, ‖g n t - z t‖ ^ 2) atTop (𝓝 0) := by
    have h := hs.div_const ((period ^ 2)^2)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [← ht,ForceDensity.hs_normalized,mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (pow_ne_zero 2 period_pos.ne'))]
  have ht : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hz.toLp z)) :=
    EnergyLimit.tendsto_toLp hg hz hd le_rfl
  have heq : (∫ t in Icc 0 T, hsNorm r (f t) ^ 2) / (period^2)^2 = ‖hz.toLp z‖ ^ 2 := by
    rw [EnergyLimit.norm_sq, ← integral_div]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    have hn := PeriodRealSobolev.norm_rescale period_pos (r:ℝ) (z t)
    unfold z at hn
    rw [PeriodRealSobolev.rescale_normalize] at hn
    rw [← ht, ForceBochner.norm_eq, hn, ← mul_assoc, ← pow_two, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (pow_ne_zero 2 period_pos.ne'))]
  rw [heq]
  apply (ht.norm.pow 2).congr'
  filter_upwards with n
  exact EnergyLimit.norm_sq (hg n)

open ForcedEvolution (phase)

/-- Recover convergence at any chosen time from a uniform flow approximation. -/
theorem flow_points (m : ℕ) {ν Δ : ℝ}
    (z : C(Icc (0:ℝ) Δ, phase m)) (u : ℕ → Reference ν Δ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc (0:ℝ) Δ,
      ‖realize m ((u n).state t) - (z t).val‖ < ε)
    (t : Icc (0:ℝ) Δ) :
    Tendsto (fun n => realize m ((u n).state t)) atTop (𝓝 (z t).val) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hu ε hε
  exact ⟨N,fun n hn => by rw [dist_eq_norm]; exact hN n hn t⟩

/-- The estimate in the form used for an arc of the continuous forced flow. -/
theorem flow_free (m : ℕ) (hm : 1 ≤ m) {ν Δ M c : ℝ}
    (hν : 0 < ν) (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (D : SmoothFreeEvolution.Data ν) (F : ℕ → Family)
    (x : phase m) (z : C(Icc (0:ℝ) Δ, phase m))
    (hz : z ⟨0,le_rfl,hΔ.le⟩ = x ∧ ∃ u : ℕ → Reference ν Δ, (∀ n, (u n).force = F n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc (0:ℝ) Δ,
      ‖realize m ((u n).state t) - (z t).val‖ < ε)
    (hF : Tendsto (fun n => forceCost m ν *
      ∫ t in Icc 0 Δ, ‖realize (m-1) (field (F n) t)‖ ^ 2) atTop (𝓝 c))
    (w : SmoothField) (hw : w ∈ solenoidalFields)
    (hb : ∀ t ∈ Icc 0 Δ, ‖realize (m+3) (D.curve w t)‖ ≤ M)
    (hsmall : Real.exp (rate m ν M * Δ) *
      (energyNorm m (x.val - realize m w) ^ 2 + c) < 1/2) :
    energyNorm m ((z ⟨Δ,hΔ.le,le_rfl⟩).val - realize m (D.curve w Δ)) ^ 2 ≤
      Real.exp (rate m ν M * Δ) * (energyNorm m (x.val - realize m w) ^ 2 + c) := by
  obtain ⟨hi,u,hf,hu⟩ := hz
  have hx := flow_points m z u hu ⟨0,le_rfl,hΔ.le⟩
  rw [hi] at hx
  exact free m hm hν hΔ.le hM D u hx (flow_points m z u hu ⟨Δ,hΔ.le,le_rfl⟩)
    (by simpa only [hf] using hF) w hw hb hsmall

end ControlFoundations.ForcedComparison
