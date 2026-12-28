module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalFreeStability
public import FlowAnalysis.PhysicalEndpointExtension

@[expose] public section

/-!
# Passing smooth stability to endpoint limits

The actual smooth-flow estimate needs a high norm of only one fixed
smooth reference. Passing it through Hm limits preserves that feature.
The resulting local estimate implies joint continuity in time and the
initial state at the reference, including time zero.
-/

noncomputable section

namespace FlowAnalysis.SmoothEndpointStabilityLimit

open Set Filter RealSmoothSobolev TorusSobolev PhysicalEndpointExtension
open DerivativeEnergyNorm PhysicalFreeStability
open scoped Topology NNReal

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

theorem norm_stability_of_tendsto {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (m : ℕ) (hm : 4 ≤ m) (hν : 0 ≤ ν)
    {ι : Type*} {l : Filter ι} [NeBot l] (u : ι → SmoothField)
    (hu : ∀ i p, PhysicalStress.divergence (u i : Plane → Plane) p = 0)
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    {x y : Sobolev (m : ℝ)} {M δ t : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ timeThreshold m M)
    (hreference : ‖realize (m + 3) v‖ ≤ M) (ht : t ∈ Icc 0 δ)
    (hx : Tendsto (fun i => realize m (u i)) l (𝓝 x))
    (hy : Tendsto (fun i => realize m (D.curve (u i) t)) l (𝓝 y))
    (hnear : energyNorm m (x - realize m v) < 1) :
    ‖y - realize m (D.curve v t)‖ ≤ Real.exp (rate m M * t) * energyNorm m (x - realize m v) := by
  have hN := (energyNorm_continuous m).continuousAt.tendsto.comp (hx.sub_const (realize m v))
  have hevent : ∀ᶠ i in l, energyNorm m (realize m (u i) - realize m v) < 1 :=
    hN.eventually_lt_const hnear
  apply le_of_tendsto_of_tendsto (hy.sub_const (realize m (D.curve v t))).norm
    (tendsto_const_nhds.mul hN)
  filter_upwards [hevent] with i hi
  have hstab := energy_stability D m hm hν hM hδ hsmall (u i) v (hu i) hv hreference
    (by simpa only [map_sub] using hi.le) t ht
  have hnorm := norm_realize_le_energyNorm m (D.curve (u i) t - D.curve v t)
  rw [map_sub] at hnorm
  exact hnorm.trans hstab

/-- A fixed-reference estimate controls joint continuity at the smooth
initial state. The estimate itself is inherited from actual smooth curves
by `norm_stability_of_tendsto`; no continuity of the endpoint map is used. -/
theorem joint_zero_of_stability {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (m : ℕ)
    (Ψ : ℝ≥0 → Phase (m : ℝ) → Phase (m : ℝ))
    (v : SmoothField) (hv : ∀ p, PhysicalStress.divergence (v : Plane → Plane) p = 0)
    (hstab : ∀ t : ℝ≥0, (t : ℝ) ≤ timeThreshold m ‖realize (m + 3) v‖ →
      ∀ x : Phase (m : ℝ), energyNorm m (x.val - realize m v) < 1 →
        ‖(Ψ t x).val - realize m (D.curve v t)‖ ≤
          Real.exp (rate m ‖realize (m + 3) v‖ * (t : ℝ)) *
            energyNorm m (x.val - realize m v)) :
    ContinuousAt (fun p : ℝ≥0 × Phase (m : ℝ) => Ψ p.1 p.2)
      (0, ofSmooth m v hv) := by
  let x := ofSmooth m v hv
  let C := rate m ‖realize (m + 3) v‖
  let δ := timeThreshold m ‖realize (m + 3) v‖
  have hδ : 0 < δ := timeThreshold_pos _ _
  have hz : (Ψ 0 x).val = realize m v := by
    have h := hstab 0 hδ.le x (by
      simp only [x, PhysicalEndpointExtension.ofSmooth_coe, sub_self, energyNorm_zero]
      norm_num)
    have hzero : ‖(Ψ 0 x).val - realize m v‖ ≤ 0 := by
      simpa only [NNReal.coe_zero, D.initial, x, PhysicalEndpointExtension.ofSmooth_coe, sub_self,
        energyNorm_zero, mul_zero] using h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
  have ht : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => (p.1 : ℝ))
      (𝓝 (0, x)) (𝓝 0) := (NNReal.continuous_coe.comp continuous_fst).continuousAt
  have hx : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => p.2.val - realize m v)
      (𝓝 (0, x)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ≥0 × Phase (m : ℝ) => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    simpa only [x, PhysicalEndpointExtension.ofSmooth_coe, sub_self] using
      (hc.tendsto (0, x)).sub_const (realize m v)
  have hN : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => energyNorm m (p.2.val - realize m v))
      (𝓝 (0, x)) (𝓝 0) := by
    simpa only [Function.comp_def, energyNorm_zero] using
      (energyNorm_continuous m).continuousAt.tendsto.comp hx
  have hExp : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => Real.exp (C * (p.1 : ℝ)))
      (𝓝 (0, x)) (𝓝 1) := by
    have he : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => C * (p.1 : ℝ))
        (𝓝 (0, x)) (𝓝 0) := by simpa only [mul_zero] using ht.const_mul C
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp he
  have href : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) =>
      ‖realize m (D.curve v p.1) - realize m v‖) (𝓝 (0, x)) (𝓝 0) := by
    simpa only [Function.comp_def, D.initial, sub_self, norm_zero] using
      (((SmoothFreeEvolution.continuousAt_zero D m v hv).tendsto.comp ht).sub_const (realize m v)).norm
  have hupper : Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) =>
      Real.exp (C * (p.1 : ℝ)) * energyNorm m (p.2.val - realize m v) +
        ‖realize m (D.curve v p.1) - realize m v‖) (𝓝 (0, x)) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hExp.mul hN).add href
  change Tendsto (fun p : ℝ≥0 × Phase (m : ℝ) => Ψ p.1 p.2) (𝓝 (0, x)) (𝓝 (Ψ 0 x))
  apply tendsto_subtype_rng.mpr
  rw [hz]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hupper
  filter_upwards [ht.eventually_lt_const hδ, hN.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with p htime hnear
  have htriangle : ‖(Ψ p.1 p.2).val - realize m v‖ ≤
      ‖(Ψ p.1 p.2).val - realize m (D.curve v p.1)‖ +
        ‖realize m (D.curve v p.1) - realize m v‖ := by
    simpa only [dist_eq_norm] using
      dist_triangle (Ψ p.1 p.2).val (realize m (D.curve v p.1)) (realize m v)
  exact htriangle.trans
    (add_le_add (hstab p.1 htime.le p.2 hnear) le_rfl)

end FlowAnalysis.SmoothEndpointStabilityLimit
